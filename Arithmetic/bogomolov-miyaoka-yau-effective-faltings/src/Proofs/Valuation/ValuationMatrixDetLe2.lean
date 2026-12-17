import Proofs.NumberField.NumberFieldPlaceMatrix18
import Proofs.General.AuxModule77

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402

open Module AuxNs6291 Val Loc
open scoped NNReal Classical

namespace AuxNs1440

variable {k : Type} [Field k] (v : Valuation k ℝ≥0) {r : ℕ}

theorem aux_le_lem_5930 {a w : Fin r → k} {s : ℝ≥0} (ha : ∀ j, v (a j) ≤ 1) (hw : ∀ j, v (w j) ≤ s) :
    v (∑ j, a j * w j) ≤ s :=
  v.map_sum_le fun j _ => by
    rw [map_mul]
    exact (mul_le_mul' (ha j) (hw j)).trans (one_mul s).le

theorem aux_sym_302 (w : Fin r → k) (c : k) (hc : v c ≤ 1) (hw : ∀ j, v (w j) ≤ 1) :
    ∃ δ : Matrix (Fin r) (Fin r) k, (∀ i j, v (δ i j) ≤ 1) ∧ v c ≤ v δ.det ∧ ∀ i, v (∑ j, δ i j * w j) ≤ v c := by
  have one (i j : Fin r) : v ((1 : Matrix (Fin r) (Fin r) k) i j) ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  by_cases h : ∀ j, w j = 0
  · exact ⟨1, one, by simpa using hc, fun i => by simp [h]⟩
  obtain ⟨j₁, h₁⟩ := not_forall.mp h
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => v (w j)) ⟨j₁, Finset.mem_univ _⟩
  have m0 : v (w m) ≠ 0 := fun e => h₁ (v.zero_iff.mp (le_zero_iff.mp (e ▸ hm j₁ (Finset.mem_univ _))))
  have m1 : w m ≠ 0 := v.ne_zero_iff.mp m0
  refine ⟨Matrix.updateCol 1 m fun i => if i = m then c else -(w i / w m), fun i j => ?_, ?_, fun i => ?_⟩
  · rw [Matrix.updateCol_apply]
    split_ifs
    · exact hc
    · rw [v.map_neg, map_div₀]
      exact div_le_one_of_le₀ (hm i (Finset.mem_univ _)) zero_le
    · exact one i j
  · rw [← Matrix.cramer_apply, Matrix.cramer_one]
    simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), Matrix.updateCol_self,
      Finset.sum_congr rfl (g := fun j => if i = j then w j else 0) fun j hj => by
        rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj), Matrix.one_apply, ite_mul, one_mul, zero_mul],
      Finset.sum_ite_eq]
    by_cases e : i = m
    · subst e
      simpa using mul_le_of_le_one_right zero_le (hw i)
    · simp [e, m1]

theorem kernel {ι : Type} (E : Finset ι) (w : ι → Fin r → k) (c : ι → k) (hc : ∀ β ∈ E, v (c β) ≤ 1)
    (hw : ∀ β ∈ E, ∀ j, v (w β j) ≤ 1) : ∃ γ : Matrix (Fin r) (Fin r) k, (∀ i j, v (γ i j) ≤ 1) ∧
      ∏ β ∈ E, v (c β) ≤ v γ.det ∧ ∀ β ∈ E, ∀ i, v (∑ j, γ i j * w β j) ≤ v (c β) := by
  induction E using Finset.induction_on with
  | empty =>
    obtain ⟨δ, h1, h2, -⟩ := aux_sym_302 v (0 : Fin r → k) 1 (by simp) (by simp)
    exact ⟨δ, h1, by simpa using h2, by simp⟩
  | insert β E hβ ih =>
    obtain ⟨γ, g1, g2, aux_sym_8244⟩ := ih (fun a h => hc a (Finset.mem_insert_of_mem h))
      fun a h => hw a (Finset.mem_insert_of_mem h)
    obtain ⟨δ, d1, d2, d3⟩ := aux_sym_302 v (fun i => ∑ j, γ i j * w β j) (c β) (hc β (Finset.mem_insert_self ..))
      fun i => aux_le_lem_5930 v (g1 i) (hw β (Finset.mem_insert_self ..))
    have e (a i) : ∑ j, (δ * γ) i j * w a j = ∑ l, δ i l * ∑ j, γ l j * w a j := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    refine ⟨δ * γ, fun i j => aux_le_lem_5930 v (d1 i) fun l => g1 l j, ?_, fun a ha i => ?_⟩
    · rw [Finset.prod_insert hβ, Matrix.det_mul, map_mul]
      exact mul_le_mul' d2 g2
    · rw [e]
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact d3 i
      · exact aux_le_lem_5930 v (d1 i) (aux_sym_8244 a ha)

theorem sum_le_of_finset_lem_64 {L : Type} [Field L] (S : AuxNs5357 L) (hS : S.auxDef_3918) (f : S.aux_sym_10325 → ℝ)
    (hf : ∀ β ∈ S.aux_decl_114, 0 < f β ∧ f (S.aux_sym_2786 β) = f β) (E : Finset S.aux_sym_10325) (hE : E ⊆ S.aux_sym_1207) :
    ∑ β ∈ E, f β ≤ (∑ β ∈ S.aux_decl_114, f β) / 2 := by
  have h1 (β) (h : β ∈ E) : β ∈ S.aux_decl_114 ∧ 0 < S.d β.1 := Finset.mem_filter.mp (hE h)
  have hd : Disjoint E (E.image S.aux_sym_2786) := Finset.disjoint_left.mpr fun β h h' => by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h'
    exact (h1 γ hγ).2.ne' ((hS.2 γ (h1 γ hγ).1).mpr (h1 _ h).2)
  have h2 : ∑ β ∈ E ∪ E.image S.aux_sym_2786, f β ≤ ∑ β ∈ S.aux_decl_114, f β := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun β h => ?_) fun β h _ => (hf β h).1.le
    rcases Finset.mem_union.mp h with h | h
    · exact (h1 β h).1
    · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h
      exact S.aux_sym_1375.mpr (h1 γ hγ).1
  rw [Finset.sum_union hd, Finset.sum_image fun _ _ _ _ h => S.aux_sym_9172 h,
    Finset.sum_congr rfl (f := fun β => f (S.aux_sym_2786 β)) fun β h => (hf β (h1 β h).1).2] at h2
  linarith

theorem aux_decl_21 (T : AuxNs210) (hb : AuxNs4600) (hm : AuxNs4953) (hs : AuxNs1833) (hp : Span) : AuxNs73 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C b r e η hη he hon
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := hs L Ω F t hB C.X b hg (η / (2 * r + 1)) (by positivity)
  have hn (β) (h : β ∈ E) : β ∈ S.aux_decl_114 := (Finset.mem_filter.mp (hE.aux_sym_8482.1 h)).1
  have hball (a : Fin r → Ω) (ha : ∀ j, b.1 (a j) ≤ 1) : ∑ j, a j • e j ∈ aux_decl_65 C.X b.1 32 :=
    ⟨he ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
      (hon a).trans_le (Finset.sup_le fun j _ => ha j)⟩
  have hO := (hb L Ω F t hB C.X b S M hM.pre 32).1
  have hlen (β) (h : β ∈ S.aux_decl_114) : 0 < M.aux_sym_272 β ∧ M.aux_sym_272 (S.aux_sym_2786 β) = M.aux_sym_272 β :=
    (T.loc.coord L Ω F t hB C.X b S M hM.pre β).2.2.2 h
  choose! l _ hl using hm L Ω F t hB C.X b S M hM.pre
  choose c hc using fun β : S.aux_sym_10325 => hM.group (S.aux_sym_2786 β).1 (M.par β)
  have c0 (β) (h : β ∈ E) : b.1 (c β) ≠ 0 := fun e => by
    have := (hlen β (hn β h)).1
    rw [AuxStruct121.aux_sym_272, hc, e] at this
    simp [aux_sym_6360] at this
  obtain ⟨γ, g1, g2, aux_sym_8244⟩ := kernel b.1 E (fun β j => l β (e j * M.gen C.X β ^ 32)) c
    (fun β _ => hc β ▸ (hM.par β).1.2.2) fun β h j => by
      have h1 : e j ∈ aux_decl_65 C.X b.1 32 := by
        simpa [Pi.single_apply] using hball (Pi.single j 1) fun i => by
          rw [Pi.single_apply]
          split_ifs <;> simp
      have h2 := (hl β (hn β h) _ ((hO _).mp h1 β)).1
      have h3 := b.1.map_add_le h2.le (b.alg_hom_le_lem (M.ev β (e j * M.gen C.X β ^ 32)))
      rwa [sub_add_cancel] at h3
  have p0 : ∏ β ∈ E, b.1 (c β) ≠ 0 := Finset.prod_ne_zero_iff.mpr c0
  have h_step_18614 : b.1 γ.det ≠ 0 := fun e => p0 (le_zero_iff.mp (e ▸ g2))
  have aux_sym_3731 : b.1 μ ≠ 0 := b.1.ne_zero_iff.mpr hE.small.1
  refine ⟨μ ^ 2 • γ, ?_, ?_, fun i => ?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hE.small.1)) (b.1.ne_zero_iff.mp h_step_18614)
  · have h1 : aux_sym_6360 (b.1 γ.det) ≤ ∑ β ∈ E, M.aux_sym_272 β := by
      refine (aux_sym_6850 (pos_iff_ne_zero.mpr p0) g2).trans_eq ?_
      rw [sum_prod_eq_of_nnreal_lem _ _ c0]
      exact Finset.sum_congr rfl fun β _ => by rw [AuxStruct121.aux_sym_272, hc]
    have h2 := sum_le_of_finset_lem_64 S hE.aux_sym_1380 M.aux_sym_272 hlen E hE.aux_sym_8482.1
    have h3 : 0 < aux_sym_6360 (b.1 μ) := (iff_of_nnreal_lem_11 aux_sym_3731).mpr hE.small.2
    rw [le_div_iff₀ (by positivity)] at hμ
    rw [Matrix.det_smul, map_mul, map_pow, map_pow, aux_lem_10854 (pow_ne_zero _ (pow_ne_zero _ aux_sym_3731)) h_step_18614, aux_lem_27474, aux_lem_27474,
      (T.aux_sym_6199.fld_1364 L Ω F t hB hg C).2.1 b S M hM hE.aux_sym_1380, AuxStruct121.aux_sym_134, Fintype.card_fin]
    push_cast
    nlinarith
  · have := hp L Ω F t hB hg C.X b S M hM E μ hE _ (hball (γ i) (g1 i)) fun β h => by
      refine (hl β (hn β h) _ ((hO _).mp (hball (γ i) (g1 i)) β)).2.mpr ?_
      rw [hc, Finset.sum_mul, map_sum]
      simpa only [smul_mul_assoc, map_smul, smul_eq_mul] using aux_sym_8244 β h i
    simpa only [Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul] using this

end AuxNs1440

theorem index (T : AuxNs210) : AuxNs73 :=
  have aux_sym_10588 := aux_lem_13435 T
  have ideal := aux_decl_849 T
  have h_step_17962 := aux_lem_31113 T aux_sym_10588 ideal (aux_lem_22256 T ideal) (aux_lem_9618 T)
  have h_step_44358 := aux_lem_19872 T
  have h_step_11999 := aux_lem_8608 T
  have aux_sym_10879 := aux_lem_22033 T h_step_44358 h_step_11999 (aux_lem_1054 T h_step_44358 h_step_11999)
  have aux_sym_6634 := aux_lem_12711 T aux_sym_10588 ideal (aux_lem_15191 T ideal) (aux_lem_18406 T aux_sym_10588 ideal)
  have pick := aux_lem_23358 T aux_sym_10588 h_step_17962 (aux_lem_2737 T AuxNs4316 aux_sym_10588 ideal h_step_17962 aux_sym_10879)
  AuxNs1440.aux_decl_21 T aux_sym_10588 (aux_lem_9026 T ideal) (aux_lem_1935 T (aux_lem_1999 T) (aux_lem_22220 T (aux_lem_4214 T.loc.skel)))
    (aux_lem_31277 T aux_sym_10588 ideal pick (aux_sym_8441 T aux_sym_10588 ideal aux_sym_6634) (aux_lem_14976 T aux_sym_10588 ideal))

end aux_sym_5167.AuxNs6225.AuxNs1402
