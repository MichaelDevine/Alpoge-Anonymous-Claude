module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyDefs3

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace aux_sym_6463.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]
open IntermediateFieldValuationNs10 WithZero

theorem aux_exists_lem_215 : ∃ t : F, AuxNs4528 k t := (aux_sym_6047.ex (k := k) (F := F)).imp fun _ h => ⟨h.1⟩

theorem aux_eq_lem_1001 (f : F) (P : aux_sym_360 k F) : aux_sym_3308 k f P = P.aux_sym_61 f := by
  have : (Function.support fun P : aux_sym_360 k F => P.aux_sym_61 f).Finite := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp [aux_sym_360.aux_sym_61]
    obtain ⟨t, h⟩ := aux_exists_lem_215 (k := k) (F := F)
    obtain ⟨D, hD⟩ := h.aux_lem_33464 hf
    exact D.hasFiniteSupport.subset fun P hP e => hP (by simp [aux_sym_360.aux_sym_61, hD P, e])
  rw [aux_sym_3308, dif_pos this]
  rfl

theorem aux_lem_5094 {f : F} (hf : f ≠ 0) : expDef f (aux_sym_3308 k f) := fun P => by rw [aux_eq_lem_1001, P.aux_eq_lem_12141 hf]

theorem aux_eq_zero_lem_2081 : aux_sym_3308 k (0 : F) = 0 := Finsupp.ext fun P => by simp [aux_eq_lem_1001, aux_sym_360.aux_sym_61]

theorem aux_lem_26630 {f : F} (hf : f ≠ 0) : AuxNs1348 f (aux_sym_3308 k f)⁻ := aux_lem_32375 (aux_lem_5094 hf)

theorem aux_eq_lem_10485 {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) : D = E := by
  obtain ⟨y, e⟩ := IntermediateFieldValuationNs10.finsupp_sum_eq_lem_5 (sub_nonneg.2 h) (N := 0) (le_antisymm (by
    rw [map_sub]; simpa using hd) (aux_le_lem_931 (sub_nonneg.2 h)))
  exact (sub_eq_zero.1 (by simpa using e)).symm

theorem aux_lem_28156 {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : aux_sym_3308 k (f * g) = aux_sym_3308 k f + aux_sym_3308 k g := Finsupp.ext fun P => by
  simp only [Finsupp.add_apply, aux_eq_lem_1001, P.aux_lem_136 hf hg]

theorem aux_eq_lem_4976 (f : F) (n : ℤ) : aux_sym_3308 k (f ^ n) = n • aux_sym_3308 k f := Finsupp.ext fun P => by
  simp only [Finsupp.smul_apply, aux_eq_lem_1001, P.aux_eq_lem_11419, smul_eq_mul]

theorem alg_hom_iff_lem_55 {f : F} : aux_sym_3308 k f = 0 ↔ f ∈ Set.range (algebraMap k F) := by
  refine ⟨fun h => by_contra fun c => ?_, by
    rintro ⟨a, rfl⟩; exact Finsupp.ext fun P => by simp [aux_eq_lem_1001, P.alg_hom_eq_zero_lem_20]⟩
  obtain ⟨P, hP⟩ := aux_lem_5192 (alg_hom_iff_lem_7.2 c) 0
  rw [map_zero, sub_zero, aux_lem_5094 (fun e => c ⟨0, by simp [e]⟩) P, h] at hP
  simp at hP

theorem finrank_eq_lem_89 {t : F} (ht : Transcendental k t) : (aux_sym_3308 k t)⁺.degree = finrank k⟮t⟯ F := by
  have h := (AuxNs4528.mk ht).aux_decl_130
  rw [aux_decl_76 (y := t⁻¹) (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹))
    (inv_mem (mem_adjoin_simple_self k t)), ← h.finrank_eq_lem_58 (aux_lem_32375 (aux_lem_267
      (aux_lem_5094 fun e : t = 0 => ht (e ▸ isAlgebraic_zero)))), neg_neg]
  rfl

theorem finrank_eq_lem_58 {t : F} (ht : Transcendental k t) : (aux_sym_3308 k t)⁻.degree = finrank k⟮t⟯ F := (AuxNs4528.mk ht).finrank_eq_lem_58 (aux_lem_26630 fun e => ht (e ▸ isAlgebraic_zero))

theorem aux_lem_19154 (f : F) : (aux_sym_3308 k f).degree = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [aux_eq_zero_lem_2081, map_zero]
  · exact aux_exists_lem_215.elim fun _ h => h.aux_eq_zero_lem_1751 (aux_lem_5094 hf)

theorem aux_iff_lem_650 {D : aux_sym_4569 k F} : D ∈ submoduleDef_46 k F ↔ ∃ f : F, f ≠ 0 ∧ aux_sym_3308 k f = D := by
  have one : aux_sym_3308 k (1 : F) = 0 := alg_hom_iff_lem_55.2 ⟨1, map_one _⟩
  refine ⟨fun h => ?_, fun ⟨f, _, h⟩ => Submodule.subset_span ⟨f, h⟩⟩
  induction h using Submodule.span_induction with
  | mem D h =>
    obtain ⟨f, rfl⟩ := h
    rcases eq_or_ne f 0 with rfl | e
    exacts [⟨1, one_ne_zero, one.trans aux_eq_zero_lem_2081.symm⟩, ⟨f, e, rfl⟩]
  | zero => exact ⟨1, one_ne_zero, one⟩
  | add D E _ _ h h' =>
    obtain ⟨f, aux_sym_1305, rfl⟩ := h
    obtain ⟨g, aux_sym_6713, rfl⟩ := h'
    exact ⟨f * g, mul_ne_zero aux_sym_1305 aux_sym_6713, aux_lem_28156 aux_sym_1305 aux_sym_6713⟩
  | smul n D _ h =>
    obtain ⟨f, aux_sym_1305, rfl⟩ := h
    exact ⟨f ^ n, zpow_ne_zero _ aux_sym_1305, aux_eq_lem_4976 f n⟩

theorem aux_iff_lem_1617 {D : aux_sym_4569 k F} {f : F} (hf : f ≠ 0) : f ∈ aux_sym_2217 D ↔ 0 ≤ aux_sym_3308 k f + D := by
  rw [aux_iff_lem_1910 hf, Finsupp.le_def]
  exact forall_congr' fun P => by
    rw [Finsupp.add_apply, aux_eq_lem_1001, Finsupp.zero_apply, neg_le_iff_add_nonneg', add_comm]

instance h_step_37904 (D : aux_sym_4569 k F) : FiniteDimensional k (aux_sym_2217 D) := aux_exists_lem_215.elim fun _ h => h.aux_lem_142 D

theorem aux_eq_lem_15831 {D : aux_sym_4569 k F} (hD : D.degree < 0) : aux_sym_2217 D = ⊥ := aux_exists_lem_215.elim fun _ h => h.aux_eq_lem_15831 hD

theorem aux_eq_lem_10696 : aux_sym_284 (0 : aux_sym_4569 k F) = 1 := by
  obtain ⟨t, h⟩ := aux_exists_lem_215 (k := k) (F := F)
  have a := h.aux_lem_3523 (D := 0) (by simp)
  have b := aux_lem_451 (D := (0 : aux_sym_4569 k F)) (s := fun _ : Unit => (1 : F))
    (linearIndependent_unique_iff.2 one_ne_zero) fun _ => exp_iff_lem_10.2 fun P => by simp
  simp only [map_zero, zero_add, Fintype.card_unique] at a b
  omega

theorem aux_lem_3523 {D : aux_sym_4569 k F} (hD : -1 ≤ D.degree) : (aux_sym_284 D : ℤ) ≤ D.degree + 1 := aux_exists_lem_215.elim fun _ h => h.aux_lem_3523 hD

theorem aux_le_lem_4985 (D : aux_sym_4569 k F) (P : aux_sym_360 k F) :
    aux_sym_284 (D - aux_sym_283 P) ≤ aux_sym_284 D ∧ aux_sym_284 D ≤ aux_sym_284 (D - aux_sym_283 P) + 1 := aux_exists_lem_215.elim fun _ h => h.aux_le_lem_4985 D P

theorem aux_le_lem_5832 (D : aux_sym_4569 k F) {E : aux_sym_4569 k F} (hE : 0 ≤ E) :
    (aux_sym_284 D : ℤ) ≤ aux_sym_284 (D - E) + E.degree := aux_exists_lem_215.elim fun _ h => h.aux_le_lem_5832 D hE

theorem aux_eq_lem_2015 {D : aux_sym_4569 k F} (hD : D ∈ submoduleDef_46 k F) (E : aux_sym_4569 k F) : aux_sym_284 (E + D) = aux_sym_284 E := by
  obtain ⟨f, aux_sym_1305, rfl⟩ := aux_iff_lem_650.1 hD
  rw [← sub_neg_eq_add, aux_sym_284, linear_map_eq_lem_31 (inv_ne_zero aux_sym_1305) (aux_lem_267 (aux_lem_5094 aux_sym_1305))]
  exact (Submodule.equivMapOfInjective _ (mul_right_injective₀ (inv_ne_zero aux_sym_1305)) _).finrank_eq.symm

theorem aux_mem_lem_1604 {D : aux_sym_4569 k F} (hD : D.degree = 0) (h : 0 < aux_sym_284 D) : D ∈ submoduleDef_46 k F := by
  obtain ⟨f, hf, aux_sym_1305⟩ := (Submodule.ne_bot_iff (aux_sym_2217 D)).1 fun e => by
    rw [aux_sym_284, e, finrank_bot] at h; exact h.false
  have := aux_eq_lem_10485 ((aux_iff_lem_1617 aux_sym_1305).1 hf) (by rw [map_add, aux_lem_19154, hD, map_zero, add_zero])
  rw [eq_neg_of_add_eq_zero_right this.symm]
  exact neg_mem (Submodule.subset_span ⟨f, rfl⟩)

theorem finsupp_sum_eq_lem_5 {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) {N : ℕ} (hN : D.degree = N) :
    ∃ y : Fin N → X, D = ∑ j, Finsupp.single (y j) 1 := IntermediateFieldValuationNs10.finsupp_sum_eq_lem_5 hD hN

theorem aux_eq_lem_13734 {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) :
    D = E := aux_eq_lem_10485 h hd

theorem aux_lem_6398 {t : F} (ht : Transcendental k t) {S : Set k} (hS : S.Finite) :
    {P : aux_sym_360 k F | P.ev t ∈ S}.Finite := (AuxNs4528.mk ht).aux_lem_6398 hS

theorem aux_lem_573 {f : F} (hf : f ≠ 0) : {P : aux_sym_360 k F | P.1 f ≠ 1}.Finite := (aux_sym_3308 k f).hasFiniteSupport.subset fun P hP e => hP (by rw [aux_lem_5094 hf P, e]; rfl)

theorem alg_hom_option_eq_lem_2 {t : F} (ht : k⟮t⟯ = ⊤) : ∃ e : Option k ≃ aux_sym_360 k F, (e none).aux_sym_61 t = -1 ∧
    ∀ a, aux_sym_3308 k (t - algebraMap k F a) = aux_sym_283 (e (some a)) - aux_sym_283 (e none) := by
  classical
  have tr : Transcendental k t := fun c => by
    obtain ⟨u, h, -⟩ := aux_sym_6047.ex (k := k) (F := F)
    have : k⟮t⟯ ≤ algebraicClosure k F := adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 c)
    exact h (mem_algebraicClosure_iff.1 (this (ht ▸ mem_top)))
  have one : ∀ a : k, finrank k⟮t - algebraMap k F a⟯ F = 1 := fun a => by
    rw [aux_decl_76 (y := t) (sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ a)) (by
      simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)),
      ht, IntermediateField.finrank_top]
  have sg : ∀ D : aux_sym_4569 k F, 0 ≤ D → D.degree = (1 : ℕ) → ∃ P, D = aux_sym_283 P := fun D h1 h2 =>
    (finsupp_sum_eq_lem_5 h1 h2).elim fun y e => ⟨y 0, by simpa using e⟩
  have ta := fun a => (aux_lem_11301 ⟨tr⟩ a).tr
  have n0 : ∀ a, t - algebraMap k F a ≠ 0 := fun a e => ta a (e ▸ isAlgebraic_zero)
  choose z hz using fun a => sg _ (posPart_nonneg _) ((finrank_eq_lem_89 (ta a)).trans (congrArg _ (one a)))
  choose w hw using fun a => sg _ (negPart_nonneg _) ((finrank_eq_lem_58 (ta a)).trans (congrArg _ (one a)))
  have aux_sym_874 : ∀ a P, P = z a ↔ P.1 (t - algebraMap k F a) < 1 := fun a P => by
    have := DFunLike.congr_fun (hz a) P
    rw [← P.aux_lem_281 (n0 a), ← aux_eq_lem_1001]
    change max (aux_sym_3308 k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have aux_sym_9569 : ∀ a P, P = w a ↔ 1 < P.1 t := fun a P => by
    have := DFunLike.congr_fun (hw a) P
    rw [show 1 < P.1 t ↔ 1 < P.1 (t - algebraMap k F a) from ⟨fun e => by
      rwa [P.1.map_sub_eq_of_lt_left ((alg_hom_lem_109 P a).trans_lt e)], fun e => not_le.1 fun c =>
        e.not_ge (P.1.map_sub_le c (alg_hom_lem_109 P a))⟩, ← not_le, ← P.aux_lem_29087, ← aux_eq_lem_1001, not_le]
    change max (-aux_sym_3308 k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have le : ∀ a, (z a).1 t ≤ 1 := fun a => by
    simpa using (z a).1.map_add_le ((aux_sym_874 a _).1 rfl).le (alg_hom_lem_109 _ a)
  have aux_sym_4684 : ∀ a, aux_sym_3308 k (t - algebraMap k F a) = aux_sym_283 (z a) - aux_sym_283 (w 0) := fun a => by
    rw [(aux_sym_9569 a _).2 ((aux_sym_9569 0 _).1 rfl), ← hz, ← hw, posPart_sub_negPart]
  refine ⟨Equiv.ofBijective (fun o => o.elim (w 0) z) ⟨?_, fun P => ?_⟩, ?_, aux_sym_4684⟩
  · rintro (_ | a) (_ | b) e
    · rfl
    · exact absurd ((aux_sym_9569 0 _).1 e.symm) (le b).not_gt
    · exact absurd ((aux_sym_9569 0 _).1 e) (le a).not_gt
    · exact congrArg _ (((z b).aux_sym_4299 ((aux_sym_874 a _).1 e.symm)).symm.trans ((z b).aux_sym_4299 ((aux_sym_874 b _).1 rfl)))
  · rcases le_or_gt (P.1 t) 1 with c | c
    exacts [⟨some _, ((aux_sym_874 _ P).2 (P.aux_lem_12156 c)).symm⟩, ⟨none, ((aux_sym_9569 0 P).2 c).symm⟩]
  · have := DFunLike.congr_fun (aux_sym_4684 0) (w 0)
    have ne : z 0 ≠ w 0 := fun e => (le 0).not_gt ((aux_sym_9569 0 _).1 e)
    change (w 0).aux_sym_61 t = -1
    simpa [aux_eq_lem_1001, ne] using this

end aux_sym_6463.V

end
