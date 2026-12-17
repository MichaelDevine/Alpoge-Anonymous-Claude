import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

namespace AuxNs5051

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (hC : AuxNs2638) (P : aux_sym_9762 k K)
include hC

theorem aux_lem_23792 (e : ℕ) {y : K} (hy : P.aux_decl_218 e y) : P.aux_decl_218 0 (y / P.aux_sym_350 ^ e) := by
  have p0 := P.aux_ne_zero_lem_266 hC.fld_1474
  by_cases aux_sym_3129 : y = 0
  · subst aux_sym_3129
    simpa using P.aux_sym_10205 0
  · have h := (P.aux_iff_lem_967 aux_sym_3129).mp hy
    refine Or.inr ?_
    rw [P.aux_eq_lem_10546 hC.aux_sym_7194 aux_sym_3129 (pow_ne_zero _ p0), P.aux_lem_108 hC.aux_sym_7194 p0, P.aux_eq_lem_12895 hC.fld_1474]
    linarith

theorem aux_iff_lem_259 (e : ℕ) {y : K} (hy : P.aux_decl_218 e y) :
    (y ≠ 0 ∧ P.aux_sym_61 y = e) ↔ P.val (y / P.aux_sym_350 ^ e) ≠ 0 := by
  have p0 := P.aux_ne_zero_lem_266 hC.fld_1474
  by_cases aux_sym_3129 : y = 0
  · subst aux_sym_3129
    simp only [ne_eq, not_true_eq_false, false_and, zero_div, false_iff, not_not]
    exact (P.aux_iff_lem_8 hC (P.aux_sym_10205 0)).mpr (P.aux_sym_10205 1)
  · have z0 : y / P.aux_sym_350 ^ e ≠ 0 := div_ne_zero aux_sym_3129 (pow_ne_zero _ p0)
    rw [P.aux_iff_lem_31 hC z0 (aux_lem_23792 hC P e hy), P.aux_eq_lem_10546 hC.aux_sym_7194 aux_sym_3129 (pow_ne_zero _ p0),
      P.aux_lem_108 hC.aux_sym_7194 p0, P.aux_eq_lem_12895 hC.fld_1474]
    constructor
    · rintro ⟨-, h⟩
      rw [h]
      ring
    · intro h
      exact ⟨aux_sym_3129, by linarith⟩

theorem sum_lem_4 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, P.aux_decl_218 0 (f i)) :
    P.val (∑ i ∈ s, f i) = ∑ i ∈ s, P.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (P.aux_iff_lem_8 hC (P.aux_sym_10205 0)).mpr (P.aux_sym_10205 1)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      P.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (h j (Finset.mem_insert_self j s))
        (P.sum_mem_of_finset_lem_38 hC.aux_sym_3120 s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem alg_hom_lem_70 (n : ℤ) (c : k) {y : K} (hy : P.aux_decl_218 n y) : P.aux_decl_218 n (algebraMap k K c * y) := by
  simpa using P.aux_sym_1014 hC.aux_sym_7194 (P.aux_sym_1816 hC.fld_124 c) hy

theorem aux_eq_lem_6666 (c : k) {y : K} (hy : P.aux_decl_218 0 y) : P.val (algebraMap k K c * y) = c * P.val y := by
  rw [P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (P.aux_sym_1816 hC.fld_124 c) hy,
    P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]

end AuxNs5051

open AuxNs5051 in
theorem aux_lem_2737 : AuxNs5051 := by
  intro T hAv hb _ hW hL L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS Z aux_sym_5944
  have hC := T.aux_sym_6199.aux_sym_5632
  have := hB.aux_lem_595
  have wr := hW L Ω F t hB X b S M hM.pre
  have li := hL L Ω F t hB hg X b S M hM hS 7
  have ex : ∀ γ : Z, ∃ w ∈ auxDef_5613 X b.1, aux_sym_6479 γ.1 (aux_decl_441 X M 15 γ.1 w) ∧
      ∀ β ∈ S.aux_decl_114, β ≠ γ.1 → β.2.aux_decl_218 2 (aux_decl_441 X M 15 β w) := by
    rintro ⟨γ, hγ⟩
    obtain ⟨a, ha, aux_sym_6589⟩ := li.1 (by norm_num) γ
    obtain ⟨a', ha', h1, h2⟩ := li.2.2 (by norm_num) γ (aux_sym_5944 γ hγ)
    exact ⟨_, ⟨a, ha, a', ha', rfl⟩, (wr.2 a ha a' ha' γ).1 aux_sym_6589 h1,
      fun β hβ aux_sym_8036 => (wr.2 a ha a' ha' β).2 hβ (h2 β hβ aux_sym_8036)⟩
  choose w hw hs hn using ex
  have aux_sym_9475 : ∀ i β, w i * M.gen X β ^ 15 ∈ M.AuxStruct4 β := fun i β =>
    ((hb L Ω F t hB X b S M hM.pre 15).1 (w i)).mp (wr.1 _ (aux_mem_lem_519 (hw i))).1 β
  let e : S.aux_sym_10325 → ℕ := fun j => if j ∈ S.aux_decl_114 then 1 else 0
  have h_step_41622 : ∀ i j : Z, j.1.2.aux_decl_218 (e j.1) (aux_decl_441 X M 15 j.1 (w i)) := by
    intro i j
    by_cases hj : j.1 ∈ S.aux_decl_114
    · simp only [e, hj, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        have h := (hs i).2
        simp only [hj, ↓reduceIte] at h
        exact Or.inr (by rw [h]; rfl)
      · exact aux_sym_9762.aux_lem_27824 _ (by norm_num) (hn i j.1 hj fun h => hij (Subtype.ext h.symm))
    · simp only [e, hj, ↓reduceIte]
      exact (hM.value j.1 _ (aux_sym_9475 i j.1)).1
  have sh : ∀ (j : Z) (y : S.K j.1.1), j.1.2.aux_decl_218 (e j.1) y →
      (aux_sym_6479 j.1 y ↔ j.1.2.val (y / j.1.2.aux_sym_350 ^ e j.1) ≠ 0) := by
    intro j y hy
    rw [← aux_iff_lem_259 hC _ _ hy]
    unfold aux_sym_6479
    by_cases hj : j.1 ∈ S.aux_decl_114 <;> simp [e, hj]
  let m : Z → Z → L := fun i j => j.1.2.val (aux_decl_441 X M 15 j.1 (w i) / j.1.2.aux_sym_350 ^ e j.1)
  obtain ⟨l, hl⟩ := hAv L Z m fun i => (sh i _ (h_step_41622 i i)).mp (hs i)
  have aux_sym_7356 : ∀ β : S.aux_sym_10325, aux_decl_441 X M 15 β (∑ i, algebraMap L Ω (l i) • w i) =
      ∑ i, algebraMap L (S.K β.1) (l i) * aux_decl_441 X M 15 β (w i) := by
    intro β
    have aux_sym_6589 : ∀ i, M.v β.1 (w i * M.gen X β ^ 15) ≤ 1 := fun i => (aux_sym_9475 i β).2.1
    unfold aux_decl_441
    rw [Finset.sum_mul, (hM.sum_lem_128 _ _ fun i _ => ?_).1]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, hM.alg_hom_eq_lem_362 (b.alg_hom_le_lem _) (aux_sym_6589 i)]
    · rw [smul_mul_assoc, hM.aux_eq_lem_1998]
      exact mul_le_one' (b.alg_hom_le_lem _) (aux_sym_6589 i)
  refine ⟨∑ i, algebraMap L Ω (l i) • w i,
    sum_of_finset_lem_10 _ _ fun i _ => aux_sym_9718 (b.alg_hom_le_lem _) (aux_mem_lem_519 (hw i)), fun γ hγ => ?_, fun β hβ h_step_4118 => ?_⟩
  · let j : Z := ⟨γ, hγ⟩
    have hy : ∀ i, γ.2.aux_decl_218 (e γ) (algebraMap L (S.K γ.1) (l i) * aux_decl_441 X M 15 γ (w i)) := fun i =>
      alg_hom_lem_70 hC _ _ _ (h_step_41622 i j)
    rw [aux_sym_7356]
    refine (sh j _ (γ.2.sum_mem_of_finset_lem_38 hC.aux_sym_3120 _ _ _ fun i _ => hy i)).mpr ?_
    rw [Finset.sum_div, sum_lem_4 hC _ _ _ fun i _ => aux_lem_23792 hC _ _ (hy i)]
    simp_rw [mul_div_assoc]
    rw [Finset.sum_congr rfl fun i _ => aux_eq_lem_6666 hC _ (l i) (aux_lem_23792 hC _ _ (h_step_41622 i j))]
    exact hl j
  · rw [aux_sym_7356]
    refine β.2.sum_mem_of_finset_lem_38 hC.aux_sym_3120 _ _ _ fun i _ => alg_hom_lem_70 hC _ _ _ (hn i β hβ fun h => h_step_4118 ?_)
    rw [h]
    exact i.2

end aux_sym_5167.AuxNs6225.Loc
