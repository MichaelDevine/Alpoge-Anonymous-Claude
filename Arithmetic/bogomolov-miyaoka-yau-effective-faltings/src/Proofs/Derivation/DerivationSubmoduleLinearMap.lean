import Proofs.Derivation.DerivationMatrixDet33
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical

namespace DerivationSubmoduleNs

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (X : Frame k F)

theorem of_derivation_finset_lem_2 (hP : auxDef_7035) {a : Derivation ℤ F F} {D D' : Finset (aux_sym_9762 k F)} {N N' : ℕ}
    (h : AuxNs1001 a D (fun P => P.aux_sym_350) N) (hD : D ⊆ D') (hN : N ≤ N') (h1 : 1 ≤ N') :
    AuxNs1001 a D' (fun P => P.aux_sym_350) N' := by
  refine ⟨fun P _ => ?_, fun P hP' => h.2 P fun hm => hP' (hD hm)⟩
  by_cases hm : P ∈ D
  · exact ⟨(h.1 P hm).1, P.aux_lem_27824 (by omega) (h.1 P hm).2⟩
  · exact ⟨P.aux_eq_lem_12895 hP, P.aux_lem_27824 (by omega) (h.2 P hm)⟩

omit [AuxNs699 k F] in
theorem aux_lem_11425 {d d' : Derivation ℤ k k} {a a' : Derivation ℤ F F} (ha : AuxNs1031 d a) (ha' : AuxNs1031 d' a') :
    AuxNs1031 (d + d') (a + a') := fun c => by
  rw [Derivation.add_apply, Derivation.add_apply, ha c, ha' c, map_add]

omit [AuxNs699 k F] in
theorem aux_lem_128 (c : k) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : AuxNs1031 d a) :
    AuxNs1031 (c • d) (algebraMap k F c • a) := fun e => by
  rw [Derivation.smul_apply, Derivation.smul_apply, ha e, smul_eq_mul, smul_eq_mul, map_mul]

theorem finset_sum_le_of_derivation_lem (hP : auxDef_7035) (h_step_46242 : derivationDef_15) (h_step_46499 : derivationFinsetSumDef_5) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (ha : AuxNs1031 d a) : ∃ (D : Finset (aux_sym_9762 k F)) (N : ℕ), ∀ D' N', D ⊆ D' → N ≤ N' →
      ∀ q ∈ X.R 2 0, aux_sym_1211 X a q = ∑ P ∈ D', P.aux_decl_4 P.aux_sym_350 (-1) (q / X.D P.aux_sym_350 ^ 2 * a P.aux_sym_350) := by
  obtain ⟨⟨D, N, h⟩, -⟩ := h_step_46242 k F X d a ha
  refine ⟨D, N + 1, fun D' N' hD hN q hq => ?_⟩
  exact h_step_46499 k F X d a D' _ N' ha (of_derivation_finset_lem_2 hP h hD (by omega) (by omega)) q hq

theorem eq_of_derivation_lem_263 (hL : AuxNs2638) (hCf : algHomDef_52) (h_step_46242 : derivationDef_15) (h_step_46499 : derivationFinsetSumDef_5) {d d' : Derivation ℤ k k}
    {a a' : Derivation ℤ F F} (ha : AuxNs1031 d a) (ha' : AuxNs1031 d' a') (q : F) (hq : q ∈ X.R 2 0) :
    aux_sym_1211 X (a + a') q = aux_sym_1211 X a q + aux_sym_1211 X a' q := by
  obtain ⟨D₁, N₁, e₁⟩ := finset_sum_le_of_derivation_lem X hL.fld_1474 h_step_46242 h_step_46499 ha
  obtain ⟨D₂, N₂, e₂⟩ := finset_sum_le_of_derivation_lem X hL.fld_1474 h_step_46242 h_step_46499 ha'
  obtain ⟨D₃, N₃, e₃⟩ := finset_sum_le_of_derivation_lem X hL.fld_1474 h_step_46242 h_step_46499 (aux_lem_11425 ha ha')
  rw [e₁ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    e₂ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    e₃ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Derivation.add_apply, mul_add]
  exact (hCf k F X P _ (P.aux_eq_lem_12895 hL.fld_1474)).1 _ _ _

theorem alg_hom_eq_of_derivation_lem_33 (hL : AuxNs2638) (hCf : algHomDef_52) (h_step_46242 : derivationDef_15) (h_step_46499 : derivationFinsetSumDef_5) (c : k) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : AuxNs1031 d a) (q : F) (hq : q ∈ X.R 2 0) :
    aux_sym_1211 X (algebraMap k F c • a) q = c * aux_sym_1211 X a q := by
  obtain ⟨D₁, N₁, e₁⟩ := finset_sum_le_of_derivation_lem X hL.fld_1474 h_step_46242 h_step_46499 ha
  obtain ⟨D₂, N₂, e₂⟩ := finset_sum_le_of_derivation_lem X hL.fld_1474 h_step_46242 h_step_46499 (aux_lem_128 c ha)
  rw [e₁ (D₁ ∪ D₂) (N₁ + N₂) Finset.subset_union_left (by omega) q hq,
    e₂ (D₁ ∪ D₂) (N₁ + N₂) Finset.subset_union_right (by omega) q hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← (hCf k F X P _ (P.aux_eq_lem_12895 hL.fld_1474)).2.1, Derivation.smul_apply, smul_eq_mul,
    Algebra.smul_def]
  ring_nf

theorem eq_of_derivation_lem_754 (hL : AuxNs2638) (hCf : algHomDef_52) (h_step_46242 : derivationDef_15) (h_step_46499 : derivationFinsetSumDef_5) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : AuxNs1031 d a) (q q' : F) (hq : q ∈ X.R 2 0) (hq' : q' ∈ X.R 2 0) :
    aux_sym_1211 X a (q + q') = aux_sym_1211 X a q + aux_sym_1211 X a q' := by
  obtain ⟨D, N, e⟩ := finset_sum_le_of_derivation_lem X hL.fld_1474 h_step_46242 h_step_46499 ha
  rw [e D N le_rfl le_rfl _ (add_mem hq hq'), e D N le_rfl le_rfl q hq, e D N le_rfl le_rfl q' hq',
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [add_div, add_mul]
  exact (hCf k F X P _ (P.aux_eq_lem_12895 hL.fld_1474)).1 _ _ _

theorem eq_of_derivation_lem_214 (hL : AuxNs2638) (hCf : algHomDef_52) (h_step_46242 : derivationDef_15) (h_step_46499 : derivationFinsetSumDef_5) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : AuxNs1031 d a) (c : k) (q : F) (hq : q ∈ X.R 2 0) :
    aux_sym_1211 X a (c • q) = c * aux_sym_1211 X a q := by
  obtain ⟨D, N, e⟩ := finset_sum_le_of_derivation_lem X hL.fld_1474 h_step_46242 h_step_46499 ha
  rw [e D N le_rfl le_rfl _ (Submodule.smul_mem _ c hq), e D N le_rfl le_rfl q hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← (hCf k F X P _ (P.aux_eq_lem_12895 hL.fld_1474)).2.1, Algebra.smul_def, Algebra.smul_def]
  ring_nf

theorem aux_eq_zero_lem_546 (hL : AuxNs2638) (h_step_34763 : derivationDef_52) (f q : F) : aux_sym_1211 X (aux_sym_31 X f) q = 0 := by
  have h : ∀ P : aux_sym_9762 k F, X.aux_sym_81 P (q * aux_sym_31 X f P.aux_sym_350 / X.D P.aux_sym_350) = X.aux_sym_81 P (q * f) := fun P => by
    rw [((h_step_34763 k F X).2.1 f).2]
    have := Frame.aux_ne_zero_lem_598 hL.fld_124 hL.aux_sym_4124 hL.fld_949 X P (P.aux_eq_lem_12895 hL.fld_1474)
    congr 1
    field_simp
  obtain ⟨S, hS, hsum⟩ := hL.fld_1305 k F X (q * f)
  unfold aux_sym_1211
  rw [finsum_congr h, finsum_eq_sum_of_support_subset _ (s := S) fun P hP => ?_]
  · exact hsum
  · by_contra hn
    exact hP (hS P hn)

theorem eq_of_derivation_lem_72 (hL : AuxNs2638) (hCf : algHomDef_52) (h_step_34763 : derivationDef_52) (h_step_46242 : derivationDef_15) (h_step_46499 : derivationFinsetSumDef_5)
    {d : Derivation ℤ k k} {a a' : Derivation ℤ F F} (ha : AuxNs1031 d a) (ha' : AuxNs1031 d a') (q : F)
    (hq : q ∈ X.R 2 0) : aux_sym_1211 X a' q = aux_sym_1211 X a q := by
  rw [((h_step_34763 k F X).2.2.2 d a ha).1 a' ha', eq_of_derivation_lem_263 X hL hCf h_step_46242 h_step_46499 ha ((h_step_34763 k F X).2.1 _).1 q hq,
    aux_eq_zero_lem_546 X hL h_step_34763, add_zero]

end DerivationSubmoduleNs

open DerivationSubmoduleNs in
theorem aux_lem_32972 : auxDef_12284 := by
  intro hL hCf h_step_34763 h_step_46242 h_step_46499 k F _ _ _ _ X
  choose A hA using fun d : Derivation ℤ k k => ((h_step_34763 k F X).1 d 0).exists
  refine ⟨LinearMap.mk₂ k (fun d (q : X.R 2 0) => aux_sym_1211 X (A d) q) (fun d d' q => ?_) (fun c d q => ?_)
    (fun d q q' => ?_) (fun c d q => ?_), fun d a ha q => ?_⟩
  · rw [← eq_of_derivation_lem_72 X hL hCf h_step_34763 h_step_46242 h_step_46499 (hA (d + d')).1 (aux_lem_11425 (hA d).1 (hA d').1) q q.2,
      eq_of_derivation_lem_263 X hL hCf h_step_46242 h_step_46499 (hA d).1 (hA d').1 q q.2]
  · rw [smul_eq_mul, ← alg_hom_eq_of_derivation_lem_33 X hL hCf h_step_46242 h_step_46499 c (hA d).1 q q.2]
    exact (eq_of_derivation_lem_72 X hL hCf h_step_34763 h_step_46242 h_step_46499 (hA (c • d)).1 (aux_lem_128 c (hA d).1) q q.2).symm
  · rw [Submodule.coe_add]
    exact eq_of_derivation_lem_754 X hL hCf h_step_46242 h_step_46499 (hA d).1 q q' q.2 q'.2
  · rw [Submodule.coe_smul, smul_eq_mul]
    exact eq_of_derivation_lem_214 X hL hCf h_step_46242 h_step_46499 (hA d).1 c q q.2
  · rw [LinearMap.mk₂_apply]
    exact eq_of_derivation_lem_72 X hL hCf h_step_34763 h_step_46242 h_step_46499 (hA d).1 ha q q.2

end aux_sym_5167.AuxNs6291.AuxNs253
