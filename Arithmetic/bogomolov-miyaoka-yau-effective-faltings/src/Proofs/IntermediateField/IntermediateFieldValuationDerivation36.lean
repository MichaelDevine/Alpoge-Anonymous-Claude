import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.AuxNs3628

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : AuxNs5357 L}
  (X : Frame Ω F) (M : AuxStruct121 Ω F S)

def auxDef_2408 (β : S.aux_sym_10325) : F := M.gen X β / (M.par β * (M.par β - M.par (S.aux_sym_2786 β)))

def algHomFinsetSumDef_2 (D : Finset (aux_sym_9762 Ω F)) (cs : aux_sym_9762 Ω F → Ω) (β : S.aux_sym_10325) : F :=
  ∑ y ∈ D with M.sp y = β,
    algebraMap Ω F (cs y) * (M.gen X β / (M.par β - algebraMap Ω F (y.val (M.par β))))

def aux_decl_489 {ρ : ℕ} (P : Finset S.aux_sym_10325) (io : S.aux_sym_10325 → Fin ρ) (D : Finset (aux_sym_9762 Ω F))
    (cs : Fin ρ → aux_sym_9762 Ω F → Ω) (β : S.aux_sym_10325) (j : Fin ρ) : F :=
  (if (β ∈ P ∨ S.aux_sym_2786 β ∈ P) ∧ j = io β then auxDef_2408 X M β else 0) + algHomFinsetSumDef_2 X M D (cs j) β

theorem eq_zero_of_finset_lem_30 {D : Finset (aux_sym_9762 Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.aux_decl_114) (cs : aux_sym_9762 Ω F → Ω)
    {β : S.aux_sym_10325} (hβ : β ∈ S.aux_decl_114) : algHomFinsetSumDef_2 X M D cs β = 0 := by
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
  rw [← h2] at hβ
  exact (hD y h1 hβ).elim

theorem alg_hom_eq_of_finset_lem {D : Finset (aux_sym_9762 Ω F)} (hinj : Set.InjOn M.sp D) (cs : aux_sym_9762 Ω F → Ω)
    {y : aux_sym_9762 Ω F} (hy : y ∈ D) : algHomFinsetSumDef_2 X M D cs (M.sp y) = algebraMap Ω F (cs y) *
      (M.gen X (M.sp y) / (M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))))) := by
  unfold algHomFinsetSumDef_2
  rw [Finset.sum_filter, Finset.sum_eq_single_of_mem y hy]
  · simp
  · intro y' hy' aux_sym_8036
    simp only [ite_eq_right_iff]
    exact fun e => absurd (hinj hy' hy e) aux_sym_8036

theorem aux_eq_lem_6596 {β : S.aux_sym_10325} (hg : M.gen X (S.aux_sym_2786 β) = -M.gen X β) (hx : M.par β ≠ 0)
    (hy : M.par (S.aux_sym_2786 β) ≠ 0) (hxy : M.par β - M.par (S.aux_sym_2786 β) ≠ 0) :
    auxDef_2408 X M (S.aux_sym_2786 β) = auxDef_2408 X M β + M.gen X β / (M.par β * M.par (S.aux_sym_2786 β)) := by
  unfold auxDef_2408
  rw [S.aux_sym_5386, hg]
  have hyx : M.par (S.aux_sym_2786 β) - M.par β ≠ 0 := fun h => hxy (by linear_combination -h)
  field_simp
  ring

theorem eq_of_finset_lem_332 {ρ : ℕ} {P : Finset S.aux_sym_10325} (hsub : P ⊆ S.aux_decl_114) {io : S.aux_sym_10325 → Fin ρ}
    (h_step_8510 : ∀ β, io (S.aux_sym_2786 β) = io β) {D : Finset (aux_sym_9762 Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.aux_decl_114)
    (cs : Fin ρ → aux_sym_9762 Ω F → Ω)
    (hn : ∀ β ∈ S.aux_decl_114, M.gen X (S.aux_sym_2786 β) = -M.gen X β ∧ M.par β ≠ 0 ∧ M.par (S.aux_sym_2786 β) ≠ 0 ∧
      M.par β - M.par (S.aux_sym_2786 β) ≠ 0) (β : S.aux_sym_10325) (j : Fin ρ) :
    aux_decl_489 X M P io D cs (S.aux_sym_2786 β) j = aux_decl_489 X M P io D cs β j +
      if (β ∈ P ∨ S.aux_sym_2786 β ∈ P) ∧ j = io β then M.gen X β / (M.par β * M.par (S.aux_sym_2786 β)) else 0 := by
  by_cases hβ : β ∈ S.aux_decl_114
  · have hβ' : S.aux_sym_2786 β ∈ S.aux_decl_114 := S.aux_sym_1375.2 hβ
    obtain ⟨hg, hx, hy, hxy⟩ := hn β hβ
    have hc : ((S.aux_sym_2786 β ∈ P ∨ S.aux_sym_2786 (S.aux_sym_2786 β) ∈ P) ∧ j = io (S.aux_sym_2786 β)) ↔
        ((β ∈ P ∨ S.aux_sym_2786 β ∈ P) ∧ j = io β) := by
      rw [S.aux_sym_5386, h_step_8510, or_comm]
    unfold aux_decl_489
    rw [eq_zero_of_finset_lem_30 X M hD _ hβ, eq_zero_of_finset_lem_30 X M hD _ hβ']
    by_cases h : (β ∈ P ∨ S.aux_sym_2786 β ∈ P) ∧ j = io β
    · rw [ite_eq_left (hc.2 h), ite_eq_left h,
        ite_eq_left h, aux_eq_lem_6596 X M hg hx hy hxy]
      ring
    · rw [ite_eq_right (mt hc.1 h), ite_eq_right h,
        ite_eq_right h]
      ring
  · have ho : S.aux_sym_2786 β = β := S.aux_iff_lem_272.1 hβ
    have h : ¬((β ∈ P ∨ S.aux_sym_2786 β ∈ P) ∧ j = io β) := fun h => hβ (by
      rw [ho, or_self] at h
      exact hsub h.1)
    rw [ite_eq_right h, add_zero, ho]

theorem aux_ne_zero_lem_317 {β : S.aux_sym_10325} (h : M.aux_sym_4658 X (-1) β.1 (M.gen X β) = 1) : M.gen X β ≠ 0 := by
  intro h0
  rw [AuxStruct121.aux_sym_4658, h0, zero_div, map_zero] at h
  exact zero_ne_one h

structure AuxStruct299 (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : AuxStruct121 Ω F S) : Prop where
  aux_sym_1281 : ∀ β x, M.Over x β → x.aux_sym_61 (M.gen X β) = X.K x
  aux_sym_7960 : ∀ β, M.gen X β ≠ 0
  clear : ∀ β ∈ S.aux_decl_114, ∀ x, M.Over x β → x.aux_sym_61 (M.par β) = 0
  coord : ∀ β x, M.Over x β → x.aux_sym_61 (M.par β - algebraMap Ω F (x.val (M.par β))) = 1
  uniq : ∀ β x x', M.Over x β → M.Over x' β → x.val (M.par β) = x'.val (M.par β) → x = x'
  node : ∀ β ∈ S.aux_decl_114, M.gen X (S.aux_sym_2786 β) = -M.gen X β ∧ M.par β ≠ 0 ∧ M.par (S.aux_sym_2786 β) ≠ 0 ∧
    M.par β - M.par (S.aux_sym_2786 β) ≠ 0
  fld_831 : ∀ β, M.par β ∈ M.AuxStruct4 β
  fld_58 : ∀ β, M.v β.1 (M.par β) = 1
  fld_2843 : ∀ β ∈ S.aux_decl_114, M.v β.1 (M.par (S.aux_sym_2786 β)) < 1
  mid : ∀ β x, M.Over x β → b (x.val (M.par β)) < 1
  ext : ∀ i c, M.v i (algebraMap Ω F c) = b c

theorem aux_lem_53 [Algebra L Ω] [AuxNs699 Ω F] (k : AuxStruct41) {t : Ω} (hB : AuxNs311 L t) (X : Frame Ω F) (b : aux_sym_3292 L t)
    (M : AuxStruct121 Ω F S) (hM : AuxNs6188 X b.1 M) : AuxStruct299 X b.1 M := by
  have hpre := hM.pre
  have h_step_24753 := k.loc.aux_sym_1281 L Ω F t hB X b S M hpre
  have h_step_50358 := k.loc.coord L Ω F t hB X b S M hpre
  have aux_sym_10268 : ∀ β ∈ S.aux_decl_114, M.par β * M.par (S.aux_sym_2786 β) ≠ 0 ∧ M.v β.1 (M.par (S.aux_sym_2786 β)) < 1 := by
    intro β hβ
    obtain ⟨c, hc0, hcb, hpc⟩ := (hpre.par β).2.2 hβ
    have h1 : M.v β.1 (M.par β) * M.v β.1 (M.par (S.aux_sym_2786 β)) = b.1 c := by
      rw [← map_mul, hpc, hpre.ext]
    rw [(h_step_50358 β).2.2.1, one_mul] at h1
    refine ⟨?_, h1 ▸ hcb⟩
    rw [hpc]
    exact (map_ne_zero _).2 hc0
  refine ⟨fun β x hx => (h_step_24753 β).1 x hx, fun β => aux_ne_zero_lem_317 X M (h_step_24753 β).2.1,
    fun β hβ => ((k.loc.clear L Ω F t hB X b S M hpre) β).2.1 hβ, fun β x hx => ((h_step_50358 β).1 x hx).2,
    fun β x x' hx hx' e => ?_, fun β hβ => ?_, fun β => (hpre.par β).1, fun β => (h_step_50358 β).2.2.1,
    fun β hβ => (aux_sym_10268 β hβ).2, fun β x hx => ((h_step_50358 β).1 x hx).1.1, hpre.ext⟩
  · obtain ⟨z, -, hz⟩ := (h_step_50358 β).2.1 _ ((h_step_50358 β).1 x hx).1
    exact (hz x ⟨hx, rfl⟩).trans (hz x' ⟨hx', e.symm⟩).symm
  · obtain ⟨hp, hlt⟩ := aux_sym_10268 β hβ
    refine ⟨(k.loc.fld_450 L Ω F t hB X b S M hpre β hβ).1, left_ne_zero_of_mul hp, right_ne_zero_of_mul hp,
      fun h => ?_⟩
    rw [← sub_eq_zero.1 h, (h_step_50358 β).2.2.1] at hlt
    exact lt_irrefl _ hlt

variable [Algebra L Ω] [AuxNs699 Ω F]

theorem of_valuation_nnreal_lem_13 (hC : AuxNs2638) {b : Valuation Ω ℝ≥0} (hF : AuxStruct299 X b M) {ρ : ℕ} {P : Finset S.aux_sym_10325} (hsub : P ⊆ S.aux_decl_114)
    {io : S.aux_sym_10325 → Fin ρ} {D : Finset (aux_sym_9762 Ω F)} (cs : Fin ρ → aux_sym_9762 Ω F → Ω) {Y Y' : S.aux_sym_10325 → aux_sym_9762 Ω F}
    (hY : ∀ β ∈ P, ∀ x, M.Over x β →
      x.aux_sym_61 (M.par β - M.par (S.aux_sym_2786 β)) = if x = Y β ∨ x = Y' β then 1 else 0)
    (x : aux_sym_9762 Ω F) (hx : ∀ β ∈ P, x ≠ Y β ∧ x ≠ Y' β) (hxD : x ∉ D) (j : Fin ρ) :
    x.aux_decl_218 (X.K x) (aux_decl_489 X M P io D cs (M.sp x) j) := by
  have hM := hC.aux_sym_7194
  refine hC.aux_sym_3120 Ω F x _ _ _ ?_ ?_
  · split_ifs with h
    · have hβ : M.sp x ∈ S.aux_decl_114 := h.1.elim (fun h => hsub h) fun h => S.aux_sym_1375.1 (hsub h)
      obtain ⟨-, hpx, -, hxy⟩ := hF.node _ hβ
      have hd : x.aux_sym_61 (M.par (M.sp x) - M.par (S.aux_sym_2786 (M.sp x))) = 0 := by
        rcases h.1 with h1 | h1
        · rw [hY _ h1 x (M.aux_sym_9276 x), ite_eq_right (by simpa using hx _ h1)]
        · have e : M.par (M.sp x) - M.par (S.aux_sym_2786 (M.sp x)) =
              -(M.par (S.aux_sym_2786 (M.sp x)) - M.par (S.aux_sym_2786 (S.aux_sym_2786 (M.sp x)))) := by
            rw [S.aux_sym_5386]
            ring
          rw [e, x.aux_sym_285 hM, hY _ h1 x (M.aux_sym_5876.2 (M.aux_sym_9276 x)),
            ite_eq_right (by simpa using hx _ h1)]
      have aux_sym_8036 : M.par (M.sp x) * (M.par (M.sp x) - M.par (S.aux_sym_2786 (M.sp x))) ≠ 0 := mul_ne_zero hpx hxy
      rw [auxDef_2408, x.aux_iff_lem_967 (div_ne_zero (hF.aux_sym_7960 _) aux_sym_8036), x.aux_eq_lem_10546 hM (hF.aux_sym_7960 _) aux_sym_8036,
        hM Ω F x _ _ hpx hxy, hF.aux_sym_1281 _ x (M.aux_sym_9276 x), hF.clear _ hβ x (M.aux_sym_9276 x), hd]
      simp
    · exact x.aux_sym_10205 _
  · refine x.sum_mem_of_finset_lem_38 hC.aux_sym_3120 _ _ _ fun y hy => ?_
    obtain ⟨h_step_27721, aux_sym_2720⟩ := Finset.mem_filter.1 hy
    have h_step_18509 : M.Over y (M.sp x) := by
      rw [← aux_sym_2720]
      exact M.aux_sym_9276 y
    have aux_sym_8036 : x.val (M.par (M.sp x)) - y.val (M.par (M.sp x)) ≠ 0 := fun e => hxD (by
      rw [hF.uniq _ x y (M.aux_sym_9276 x) h_step_18509 (sub_eq_zero.1 e)]
      exact h_step_27721)
    have aux_sym_3994 : M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))) =
        algebraMap Ω F (x.val (M.par (M.sp x)) - y.val (M.par (M.sp x))) +
          (M.par (M.sp x) - algebraMap Ω F (x.val (M.par (M.sp x)))) := by
      rw [map_sub]
      ring
    have hc0 := hC.fld_124 Ω F x _ aux_sym_8036
    have hz : x.aux_sym_61 (M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x)))) = 0 := by
      rw [aux_sym_3994, x.aux_lem_25731 hC ((map_ne_zero _).2 aux_sym_8036) (by rw [hc0, hF.coord _ x (M.aux_sym_9276 x)]; norm_num),
        hc0]
    by_cases h_step_18726 : M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))) = 0
    · rw [h_step_18726, div_zero, mul_zero]
      exact x.aux_sym_10205 _
    have h2 : x.aux_decl_218 (X.K x)
        (M.gen X (M.sp x) / (M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))))) := by
      rw [x.aux_iff_lem_967 (div_ne_zero (hF.aux_sym_7960 _) h_step_18726), x.aux_eq_lem_10546 hM (hF.aux_sym_7960 _) h_step_18726, hF.aux_sym_1281 _ x (M.aux_sym_9276 x),
        hz, sub_zero]
    simpa using x.aux_sym_1014 hM (x.aux_sym_1816 hC.fld_124 (cs j y)) h2

theorem eq_of_valuation_nnreal_lem_9 (hC : AuxNs2638) {b : Valuation Ω ℝ≥0} (hF : AuxStruct299 X b M) {ρ : ℕ} {P : Finset S.aux_sym_10325} (hsub : P ⊆ S.aux_decl_114)
    {io : S.aux_sym_10325 → Fin ρ} {D : Finset (aux_sym_9762 Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.aux_decl_114) (hinj : Set.InjOn M.sp D)
    (cs : Fin ρ → aux_sym_9762 Ω F → Ω) {y : aux_sym_9762 Ω F} (hy : y ∈ D) (j : Fin ρ) {q : F}
    (hq : y.aux_decl_218 (-(2 * X.K y)) q) :
    X.aux_sym_81 y (aux_decl_489 X M P io D cs (M.sp y) j * q) = cs j y * y.val (q * M.gen X (M.sp y) ^ 2) := by
  have hM := hC.aux_sym_7194
  have hβ := hD y hy
  have hc : ¬((M.sp y ∈ P ∨ S.aux_sym_2786 (M.sp y) ∈ P) ∧ j = io (M.sp y)) := by
    rw [S.aux_iff_lem_272.1 hβ, or_self]
    exact fun h => hβ (hsub h.1)
  unfold aux_decl_489
  rw [ite_eq_right hc, zero_add, alg_hom_eq_of_finset_lem X M hinj _ hy, mul_assoc,
    (hC.fld_2548 Ω F X y _ 0 (cs j y)).2]
  congr 1
  have aux_sym_10234 := hF.coord _ y (M.aux_sym_9276 y)
  have h_step_18726 : M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))) ≠ 0 := fun h => by
    rw [h, y.aux_sym_210] at aux_sym_10234
    exact zero_ne_one aux_sym_10234
  have h1 : y.aux_decl_218 (X.K y - 1)
      (M.gen X (M.sp y) / (M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))))) := by
    rw [y.aux_iff_lem_967 (div_ne_zero (hF.aux_sym_7960 _) h_step_18726), y.aux_eq_lem_10546 hM (hF.aux_sym_7960 _) h_step_18726, hF.aux_sym_1281 _ y (M.aux_sym_9276 y), aux_sym_10234]
  rw [hC.fld_1124 Ω F X y _ _ aux_sym_10234 (y.aux_lem_27824 (le_of_eq (by ring)) (y.aux_sym_1014 hM h1 hq))]
  have hg : M.gen X (M.sp y) = 1 / X.D (M.par (M.sp y)) := by simp [AuxStruct121.gen, hβ]
  have hd : X.D (M.par (M.sp y)) ≠ 0 := fun h => hF.aux_sym_7960 (M.sp y) (by rw [hg, h, div_zero])
  congr 1
  rw [map_sub, Derivation.map_algebraMap, sub_zero, hg]
  field_simp

theorem eq_of_valuation_nnreal_lem_2 (hC : AuxNs2638) {b : Valuation Ω ℝ≥0} (hF : AuxStruct299 X b M) {ρ : ℕ} {P : Finset S.aux_sym_10325} (hsub : P ⊆ S.aux_decl_114)
    {io : S.aux_sym_10325 → Fin ρ} (h_step_8510 : ∀ β, io (S.aux_sym_2786 β) = io β) {D : Finset (aux_sym_9762 Ω F)}
    (hD : ∀ y ∈ D, M.sp y ∉ S.aux_decl_114) (cs : Fin ρ → aux_sym_9762 Ω F → Ω) {β : S.aux_sym_10325} (hβ : β ∈ P) {y : aux_sym_9762 Ω F}
    (hy : M.Over y β) (j : Fin ρ) {q : F} (hq : y.aux_decl_218 (-(2 * X.K y)) q) :
    X.aux_sym_81 y (aux_decl_489 X M P io D cs (M.sp y) j * q) = if j = io β then X.aux_sym_81 y (auxDef_2408 X M β * q) else 0 := by
  have hM := hC.aux_sym_7194
  have h_step_29713 := hsub hβ
  have h_step_42829 := S.aux_sym_1375.2 h_step_29713
  have aux_sym_6647 : X.aux_sym_81 y 0 = 0 := by simpa using (hC.fld_2548 Ω F X y 0 0 0).2
  rcases M.aux_sym_5340 hy (M.aux_sym_9276 y) with e | e
  · unfold aux_decl_489
    rw [e, eq_zero_of_finset_lem_30 X M hD _ h_step_29713, add_zero]
    by_cases hj : j = io β
    · rw [ite_eq_left ⟨Or.inl hβ, hj⟩, ite_eq_left hj]
    · rw [ite_eq_right (fun h => hj h.2), ite_eq_right hj, zero_mul, aux_sym_6647]
  · have hc : ((S.aux_sym_2786 β ∈ P ∨ S.aux_sym_2786 (S.aux_sym_2786 β) ∈ P) ∧ j = io (S.aux_sym_2786 β)) ↔ j = io β := by
      rw [S.aux_sym_5386, h_step_8510]
      exact ⟨fun h => h.2, fun h => ⟨Or.inr hβ, h⟩⟩
    unfold aux_decl_489
    rw [e, eq_zero_of_finset_lem_30 X M hD _ h_step_42829, add_zero]
    by_cases hj : j = io β
    · obtain ⟨hg, hx, hy', hxy⟩ := hF.node β h_step_29713
      have hxy0 : M.par β * M.par (S.aux_sym_2786 β) ≠ 0 := mul_ne_zero hx hy'
      have h1 : y.aux_decl_218 (X.K y) (M.gen X β / (M.par β * M.par (S.aux_sym_2786 β))) := by
        rw [y.aux_iff_lem_967 (div_ne_zero (hF.aux_sym_7960 β) hxy0), y.aux_eq_lem_10546 hM (hF.aux_sym_7960 β) hxy0, hM Ω F y _ _ hx hy',
          hF.aux_sym_1281 β y hy, hF.clear β h_step_29713 y hy, hF.clear _ h_step_42829 y (M.aux_sym_5876.2 hy)]
        simp
      rw [ite_eq_left (hc.2 hj), ite_eq_left hj, aux_eq_lem_6596 X M hg hx hy' hxy, add_mul,
        (hC.fld_2548 Ω F X y _ _ 0).1,
        hC.fld_2770 Ω F X y _ (y.aux_lem_27824 (le_of_eq (by ring)) (y.aux_sym_1014 hM h1 hq)), add_zero]
    · rw [ite_eq_right (mt hc.1 hj), ite_eq_right hj, zero_mul, aux_sym_6647]

end aux_sym_5167.AuxNs6225.AuxNs18.AuxNs3628
