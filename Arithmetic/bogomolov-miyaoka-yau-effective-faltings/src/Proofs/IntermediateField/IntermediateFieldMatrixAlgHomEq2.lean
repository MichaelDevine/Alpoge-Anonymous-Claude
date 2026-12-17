import Proofs.IntermediateField.IntermediateFieldValuationMatrix11

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace AuxNs1889

variable {L Ω F ι : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] {t : Ω}

theorem aux_lem_6052 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (hC : AuxNs2638) (x : aux_sym_9762 k F)
    (A : Finset ι) (c : ι → k) (a : ι → F) (ha : ∀ i, x.aux_decl_218 0 (a i)) :
    x.aux_decl_218 0 (∑ i ∈ A, algebraMap k F (c i) * a i) ∧
      x.val (∑ i ∈ A, algebraMap k F (c i) * a i) = ∑ i ∈ A, c i * x.val (a i) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨Or.inl rfl, by simpa using x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 0⟩
  | insert j A hj ih =>
    have h1 : x.aux_decl_218 0 (algebraMap k F (c j) * a j) := by
      simpa using x.aux_sym_1014 hC.aux_sym_7194 (x.aux_sym_1816 hC.fld_124 (c j)) (ha j)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, x.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 h1 ih.1,
      ih.2, ← Algebra.smul_def, x.aux_lem_119 hC _ (ha j), Algebra.smul_def]
    exact ⟨hC.aux_sym_3120 k F x 0 _ _ h1 ih.1, rfl⟩

theorem aux_sym_8767 [AuxNs699 Ω F] (k : AuxStruct41) (hF : AuxStruct302) (ht : AuxNs311 L t) {s : ι → F} (hs : s ≠ 0) (y : aux_sym_9762 Ω F) :
    ∃ z : ι → L, z ≠ 0 ∧ ∀ l, l ⬝ᵥ z ≠ 0 → aux_decl_730 Ω s l ≠ 0 ∧ aux_sym_1389 Ω s (aux_decl_730 Ω s l) y = 0 := by
  have hC := k.aux_sym_5632
  obtain ⟨f1, f2, ⟨i, hi, aux_sym_2616⟩, -⟩ := (hF L Ω F t ht ι s hs).1 y
  have hr : ∀ e, y.aux_decl_218 0 (s e / s i) := fun e => by
    have := y.aux_sym_1014 hC.aux_sym_7194 (f2 e) (b := (s i)⁻¹) (m := -low s y) (Or.inr (by rw [y.aux_eq_lem_15486 hC.aux_sym_7194 hi, aux_sym_2616]))
    rwa [add_neg_cancel, ← div_eq_mul_inv] at this
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero L (one_ne_zero : (1 : Ω) ≠ 0)
  refine ⟨fun e => μ (y.val (s e / s i)), Function.ne_iff.2 ⟨i, by rwa [div_self hi, y.aux_lem_319 hC]⟩, fun l hl => ?_⟩
  obtain ⟨h1, h2⟩ := aux_lem_6052 hC y Finset.univ (fun e => algebraMap L Ω (l e)) _ hr
  have e : ∑ e, algebraMap Ω F (algebraMap L Ω (l e)) * (s e / s i) = aux_decl_730 Ω s l / s i := by
    simp only [aux_decl_730, Finset.sum_div, mul_div_assoc]
  rw [e] at h1 h2
  have h3 : y.val (aux_decl_730 Ω s l / s i) ≠ 0 := fun h => hl (by
    have := congrArg μ (h2.symm.trans h)
    simpa only [map_sum, ← Algebra.smul_def, map_smul, map_zero, dotProduct, smul_eq_mul (α := L)] using this)
  have h4 : aux_decl_730 Ω s l ≠ 0 := fun h => h3 (by
    simpa [h] using y.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 0)
  have h5 := (y.aux_iff_lem_31 hC (div_ne_zero h4 hi) h1).1 h3
  rw [y.aux_eq_lem_10546 hC.aux_sym_7194 h4 hi, aux_sym_2616] at h5
  exact ⟨h4, by rw [aux_sym_1389, Finsupp.add_apply, aux_sym_171 hC.fld_2726 h4, f1, ← sub_eq_add_neg, h5]⟩

end AuxNs1889

theorem aux_sym_10682 : auxDef_4669 := by
  intro k aux_sym_3262 hF hG L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Φ Y hs
  have hC := k.aux_sym_5632
  obtain ⟨X⟩ := k.aux_lem_30523 (Ω := Ω) (F := F)
  obtain ⟨𝒜, hM, hΦ, -, Z, aux_sym_5944⟩ := aux_sym_3262.atlas L Ω F t ht X Φ
  choose z aux_sym_7014 aux_sym_619 using AuxNs1889.aux_sym_8767 k hF ht hs0
  obtain ⟨y₀⟩ := (hC.fld_2430 Ω F).nonempty
  refine ⟨((insert y₀ Y).image z ∪ (Z ×ˢ Finset.univ).image fun p e => p.1 (s e / s p.2)).erase 0,
    Finset.notMem_erase _ _, fun l hl => ?_⟩
  have h1 := fun y hy => aux_sym_619 y l (hl _ (Finset.mem_erase.2 ⟨aux_sym_7014 y, Finset.mem_union_left _
    (Finset.mem_image_of_mem z (a := y) hy)⟩))
  refine ⟨⟨(h1 y₀ (Finset.mem_insert_self _ _)).1, (hF L Ω F t ht ι s hs0).2.2.1 l, fun b => ?_⟩,
    fun y hy => (h1 y (Finset.mem_insert_of_mem hy)).2⟩
  obtain ⟨g1, -, aux_sym_8244, aux_sym_10718, -⟩ := hG L Ω F t ht X b _ _ (hM b) ι s Φ hs (hΦ b)
  obtain ⟨-, aux_sym_6212, aux_sym_2337, -⟩ := aux_sym_3262.one L Ω F t ht X b _ _ (hM b) _ g1
  rcases aux_sym_5944 b with h | ⟨R, r1, -, r2⟩
  · obtain ⟨i⟩ := (𝒜.S b).pos
    refine ⟨_, _, (𝒜.M b).v i (aux_decl_730 Ω s l) / nnrealISupDef (𝒜.M b) (auxDef_1682 (𝒜.M b) s) i, hM b, hΦ b, fun i' => ?_⟩
    rw [Subsingleton.elim i' i, ← (aux_sym_10718 i).2, div_mul_cancel₀ _ (aux_sym_2337 i)]
  refine ⟨_, _, 1, hM b, hΦ b, fun i => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := r1 i
  obtain ⟨ζ, hζ, aux_sym_1252⟩ := r2 β hβ
  obtain ⟨⟨a, ha⟩, aux_sym_1654⟩ := aux_sym_8244 β
  have ha0 : s a ≠ 0 := ha ▸ g1.ne β
  rw [← ha] at aux_sym_1654
  have hV := (hM b).toAuxStruct159
  have hc : ∀ e, (𝒜.M b).v β.1 (aux_sym_2745 Ω (l e)) ≤ 1 := fun e => by rw [hV.ext]; exact b.alg_hom_le_lem _
  obtain ⟨e1, e2⟩ := hV.sum_lem_128 (i := β.1) Finset.univ (fun e => aux_sym_2745 Ω (l e) * (s e / s a))
    fun e _ => hV.aux_le_lem_6363 (hc e) (aux_sym_1654 e).2.1
  have e : ∑ e, aux_sym_2745 Ω (l e) * (s e / s a) = aux_decl_730 Ω s l / s a := by simp only [aux_decl_730, Finset.sum_div, mul_div_assoc]
  rw [e] at e1 e2
  simp only [fun e => hV.aux_sym_6601 β.1 _ _ (hc e) (aux_sym_1654 e).2.1, hV.aux_sym_4371] at e1
  have aux_sym_7858 := (AuxNs1889.aux_lem_6052 hC β.2 Finset.univ l _ fun e => ((k.aux_sym_21 ht X (hM b)).value β _ (aux_sym_1654 e)).1).2
  have aux_sym_755 : l ⬝ᵥ (fun e => ζ (s e / s a)) ≠ 0 := hl _ (Finset.mem_erase.2 ⟨Function.ne_iff.2 ⟨a, by
    rw [← aux_sym_1252 _ (hs.2 a a), div_self ha0, AuxStruct285.ev, hV.aux_lem_22769, β.2.aux_lem_319 hC]
    exact one_ne_zero⟩, Finset.mem_union_right _ (Finset.mem_image.2 ⟨(ζ, a), by simpa using hζ, rfl⟩)⟩)
  have aux_sym_6595 := (hV.aux_iff_lem_2068 e2).2 fun h => aux_sym_755 (by
    rw [← e1, h] at aux_sym_7858
    simp only [dotProduct, fun e => (aux_sym_1252 _ (hs.2 e a)).symm, AuxStruct285.ev, ← aux_sym_7858]
    simpa using β.2.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 0)
  rw [map_div₀, div_eq_one_iff_eq ((map_ne_zero _).2 ha0)] at aux_sym_6595
  rw [one_mul, ← (aux_sym_10718 _).2, (aux_sym_6212 β).2.2.1, aux_sym_6595, ha]

end aux_sym_5167.AuxNs6225.Inter
