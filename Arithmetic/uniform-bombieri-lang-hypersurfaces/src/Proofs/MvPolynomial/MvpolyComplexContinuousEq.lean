import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open Set Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)

section h_step_9760
variable {X E E' S I I' : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace S] [TopologicalSpace I] [TopologicalSpace I']

private theorem eq_of_continuous_lem_4 {q : E → S} {y : X → S} (hy : Continuous y) {x : X}
    (h : IsEvenlyCovered q (y x) I) :
    IsEvenlyCovered (fun z : {z : X × E // y z.1 = q z.2} => z.1.1) x I := by
  obtain ⟨hI, U, hxU, hU, h_step_51167, H, hH⟩ := h
  have hmem : ∀ z : (fun z : {z : X × E // y z.1 = q z.2} => z.1.1) ⁻¹' (y ⁻¹' U), z.1.1.2 ∈ q ⁻¹' U :=
    fun z => by
      have h1 : y z.1.1.1 ∈ U := z.2
      rw [mem_preimage, ← z.1.2]
      exact h1
  have h_step_14939 : ∀ w : (y ⁻¹' U) × I, y w.1.1 = q (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1 := fun w => by
    rw [← hH, H.apply_symm_apply]
  refine ⟨hI, y ⁻¹' U, hxU, hU.preimage hy,
    hU.preimage (hy.comp (continuous_fst.comp continuous_subtype_val)), ?_⟩
  refine ⟨?_, ?_⟩
  · exact
      { toFun z := (⟨z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2)
        invFun w := ⟨⟨(w.1.1, (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1), h_step_14939 w⟩, w.1.2⟩
        left_inv z := by
          have he : ((⟨y z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2) : U × I) = H ⟨z.1.1.2, hmem z⟩ :=
            Prod.ext (Subtype.ext ((hH _).trans z.1.2.symm).symm) rfl
          apply Subtype.ext; apply Subtype.ext
          simp only [he, Homeomorph.symm_apply_apply]
        right_inv w := by
          have he : (⟨(H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1, hmem ⟨⟨(w.1.1, (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1), h_step_14939 w⟩,
              w.1.2⟩⟩ : q ⁻¹' U) = H.symm (⟨y w.1.1, w.1.2⟩, w.2) := rfl
          simp only [he, Homeomorph.apply_symm_apply]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  · intro; rfl

private theorem aux_eq_lem_9055 {q : E → S} {q' : E' → S} {s : S}
    (h : IsEvenlyCovered q s I) (h' : IsEvenlyCovered q' s I') :
    IsEvenlyCovered (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) s (I × I') := by
  obtain ⟨hI, U, hsU, hU, h_step_51167, H, hH⟩ := h
  obtain ⟨hI', U', h_step_48889, hU', h_step_42836, H', h_step_47210⟩ := h'
  have hopen : IsOpen ((fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U')) := by
    have : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =
        (fun p : {p : E × E' // q p.1 = q' p.2} => p.1.1) ⁻¹' (q ⁻¹' U) ∩
          (fun p : {p : E × E' // q p.1 = q' p.2} => p.1.2) ⁻¹' (q' ⁻¹' U') := by
      ext p
      simp only [mem_preimage, mem_inter_iff, p.2]
    rw [this]
    exact (h_step_51167.preimage (by fun_prop)).inter (h_step_42836.preimage (by fun_prop))
  have h_step_25680 : ∀ p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U'), p.1.1.2 ∈ q' ⁻¹' U' :=
    fun p => by
      have h1 : q p.1.1.1 ∈ U ∩ U' := p.2
      rw [mem_preimage, ← p.1.2]
      exact h1.2
  have hq : ∀ w : (U ∩ U' : Set S) × (I × I'), q (H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1 = w.1.1 := fun w => by
    rw [← hH, H.apply_symm_apply]
  have hq' : ∀ w : (U ∩ U' : Set S) × (I × I'), q' (H'.symm (⟨w.1.1, w.1.2.2⟩, w.2.2)).1 = w.1.1 := fun w => by
    rw [← h_step_47210, H'.apply_symm_apply]
  have hc : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =>
      (⟨p.1.1.1, p.2.1⟩ : q ⁻¹' U) := by fun_prop
  have hc' : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =>
      (⟨p.1.1.2, h_step_25680 p⟩ : q' ⁻¹' U') := by fun_prop
  have h_step_9736 : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') => q p.1.1.1 := by
    exact (continuous_subtype_val.comp (H.continuous.comp hc).fst).congr fun p => hH _
  refine ⟨inferInstance, U ∩ U', ⟨hsU, h_step_48889⟩, hU.inter hU', hopen, ?_⟩
  refine ⟨?_, ?_⟩
  · exact
      { toFun p := (⟨q p.1.1.1, p.2⟩, ((H ⟨p.1.1.1, p.2.1⟩).2, (H' ⟨p.1.1.2, h_step_25680 p⟩).2))
        invFun w := ⟨⟨((H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1, (H'.symm (⟨w.1.1, w.1.2.2⟩, w.2.2)).1),
          (hq w).trans (hq' w).symm⟩, by
            show q (H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1 ∈ U ∩ U'
            rw [hq w]; exact w.1.2⟩
        left_inv p := by
          have he : ((⟨q p.1.1.1, p.2.1⟩, (H ⟨p.1.1.1, p.2.1⟩).2) : U × I) = H ⟨p.1.1.1, p.2.1⟩ :=
            Prod.ext (Subtype.ext (hH ⟨p.1.1.1, p.2.1⟩).symm) rfl
          have aux_sym_7719 : ((⟨q p.1.1.1, p.2.2⟩, (H' ⟨p.1.1.2, h_step_25680 p⟩).2) : U' × I') = H' ⟨p.1.1.2, h_step_25680 p⟩ :=
            Prod.ext (Subtype.ext ((h_step_47210 _).trans p.1.2.symm).symm) rfl
          apply Subtype.ext; apply Subtype.ext
          simp only [he, aux_sym_7719, Homeomorph.symm_apply_apply]
        right_inv w := by
          refine Prod.ext (Subtype.ext (hq w)) ?_
          have h1 := congrArg Prod.snd (H.apply_symm_apply (⟨w.1.1, w.1.2.1⟩, w.2.1))
          have h2 := congrArg Prod.snd (H'.apply_symm_apply (⟨w.1.1, w.1.2.2⟩, w.2.2))
          exact Prod.ext h1 h2
        continuous_toFun :=
          (h_step_9736.subtype_mk _).prodMk ((H.continuous.comp hc).snd.prodMk (H'.continuous.comp hc').snd)
        continuous_invFun := by fun_prop }
  · intro; rfl

end h_step_9760

section h_step_23760
variable {X : Type} [TopologicalSpace X] {n d : ℕ}

private def cardDef_136 (E E' : AuxNs1691 d) : AuxNs1691 d where
  E := {p : E.E × E'.E // E.q p.1 = E'.q p.2}
  q p := E.q p.1.1
  deg := E.deg * E'.deg
  deg_pos := Nat.mul_pos E.deg_pos E'.deg_pos
  covering y hy := (aux_eq_lem_9055 (E.covering y hy) (E'.covering y hy)).to_isEvenlyCovered_preimage
  card y hy := by
    have himage : Subtype.val '' ((fun p : {p : E.E × E'.E // E.q p.1 = E'.q p.2} => E.q p.1.1) ⁻¹' {y}) =
        (E.q ⁻¹' {y}) ×ˢ (E'.q ⁻¹' {y}) := by
      ext p
      constructor
      · rintro ⟨p, hp, rfl⟩
        simp only [mem_preimage, mem_singleton_iff] at hp
        exact ⟨hp, show E'.q p.1.2 = y from p.2.symm.trans hp⟩
      · rintro ⟨hp, hp'⟩
        simp only [mem_preimage, mem_singleton_iff] at hp hp'
        exact ⟨⟨p, hp.trans hp'.symm⟩, hp, rfl⟩
    rw [← Subtype.val_injective.encard_image, himage, encard_prod, E.card y hy, E'.card y hy]
    push_cast
    rfl

private theorem aux_lem_27618 (U : aux_sym_2191 X n) {y : X → AuxStruct22 (d + 2)} (hy : U.continuousDef_25 y) (E : AuxNs1691 (d + 2)) :
    U.AuxNs151 (E.proj y) E.deg := by
  refine ⟨fun x _ => (eq_of_continuous_lem_4 hy.1 (E.covering (y x) (hy.2.1 x).1)).to_isEvenlyCovered_preimage,
    fun x _ => ?_⟩
  have hinj : InjOn (fun z : E.Over y => z.1.2) (E.proj y ⁻¹' {x}) := by
    intro z hz w hw h
    simp only [mem_preimage, mem_singleton_iff, AuxNs1691.proj] at hz hw
    exact Subtype.ext (Prod.ext (hz.trans hw.symm) h)
  have himage : (fun z : E.Over y => z.1.2) '' (E.proj y ⁻¹' {x}) = E.q ⁻¹' {y x} := by
    ext e
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [mem_preimage, mem_singleton_iff, AuxNs1691.proj] at hz ⊢
      rw [← z.2, hz]
    · intro he
      exact ⟨⟨(x, e), (mem_singleton_iff.1 he).symm⟩, rfl, rfl⟩
  rw [← hinj.encard_image, himage, E.card _ (hy.2.1 x).1]

private theorem sum_mem_of_finset_lem (aux_sym_3024 : mvpolyPolyComplexDef_9) (U : aux_sym_2191 X n) (hU : U.mvpolyEvalDef_9) {ι : Type*} (s : Finset ι)
    (B : ι → X → ℝ) (h : ∀ i ∈ s, U.AuxNs670 (B i)) : U.AuxNs670 (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, aux_sym_6647, -, aux_sym_1264, -⟩ := aux_sym_3024 n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_6647
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact aux_sym_1264 _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem aux_lem_23602 (aux_sym_3024 : mvpolyPolyComplexDef_9) (U : aux_sym_2191 X n) (hU : U.mvpolyEvalDef_9) {f g : X → ℂ}
    (hf : U.AuxNs3221 f) (hg : U.AuxNs3221 g) : U.AuxNs3221 fun x => f x - g x := by
  obtain ⟨aux_sym_8159, h_step_35653, heq, -⟩ := aux_sym_3024 n X U hU
  have hc : U.AuxNs3221 fun _ => (-1 : ℂ) := heq _ _ (aux_sym_8159 (MvPolynomial.C (-1))) fun x _ => by simp
  exact heq _ _ (h_step_35653 _ _ hf (h_step_35653 _ _ hc hg).2).1 fun x _ => by simp [sub_eq_add_neg]

private theorem aux_lt_lem_788 {U : aux_sym_2191 X n} {y : X → AuxStruct22 (d + 2)} (hy : U.continuousDef_25 y) (x : X) : 0 < aux_sym_1914 (y x) := by
  have h1 : ‖y x 1‖ ^ 2 ≤ aux_sym_1914 (y x) :=
    Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)
  rw [(hy.2.1 x).2.2, norm_one, one_pow] at h1
  linarith

private theorem aux_lem_15667 {U : aux_sym_2191 X n} {y : X → AuxStruct22 (d + 2)} (hy : U.continuousDef_25 y) : U.AuxNs670 (aux_sym_18 y) :=
  ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ => ⟨aux_lt_lem_788 hy x, rfl⟩⟩

private theorem norm_log_lem_4 (aux_sym_3024 : mvpolyPolyComplexDef_9) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {y : X → AuxStruct22 (d + 2)}
    (hy : U.continuousDef_25 y) {i j : Fin (d + 2)} (hij : i ≠ j) :
    U.AuxNs670 fun x => Real.log (‖y x i - y x j‖ ^ 2) := by
  refine ⟨1, fun _ x => y x i - y x j, fun _ => aux_lem_23602 aux_sym_3024 U hU (hy.2.2 i) (hy.2.2 j), fun x _ => ?_⟩
  have hsq : aux_sym_7962.aux_sym_273 (fun (_ : Fin 1) x => y x i - y x j) x = ‖y x i - y x j‖ ^ 2 := by
    simp [aux_sym_7962.aux_sym_273, aux_sym_1914]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ((hy.2.1 x).1.ne hij))) 2, rfl⟩

private theorem norm_log_le_lem_2 {U : aux_sym_2191 X n} {y : X → AuxStruct22 (d + 2)} (hy : U.continuousDef_25 y) (x : X)
    {i j : Fin (d + 2)} (hij : i ≠ j) : 0 ≤ aux_sym_18 y x - Real.log (‖y x i - y x j‖ ^ 2) + Real.log 2 := by
  have hN := aux_lt_lem_788 hy x
  have ha : 0 < ‖y x i - y x j‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ((hy.2.1 x).1.ne hij))) 2
  have h_step_16059 : ‖y x i‖ ^ 2 + ‖y x j‖ ^ 2 ≤ aux_sym_1914 (y x) := by
    rw [← Finset.sum_pair (f := fun k => ‖y x k‖ ^ 2) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => by positivity
  have h_step_35581 : ‖y x i - y x j‖ ≤ ‖y x i‖ + ‖y x j‖ := norm_sub_le _ _
  have hle : ‖y x i - y x j‖ ^ 2 ≤ 2 * aux_sym_1914 (y x) := by
    nlinarith [norm_nonneg (y x i - y x j), sq_nonneg (‖y x i‖ - ‖y x j‖)]
  have aux_sym_5417 := Real.log_le_log ha hle
  rw [Real.log_mul two_ne_zero hN.ne'] at aux_sym_5417
  simp only [aux_sym_18]
  linarith

private theorem aux_lem_4798 (aux_sym_3024 : mvpolyPolyComplexDef_9) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {y : X → AuxStruct22 (d + 2)}
    (hy : U.continuousDef_25 y) : U.AuxNs179 (aux_sym_153 y) := by
  refine ⟨∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, aux_sym_18 y, ∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i,
    fun x => Real.log (‖y x i - y x j‖ ^ 2),
    sum_mem_of_finset_lem aux_sym_3024 U hU _ _ fun i _ => sum_mem_of_finset_lem aux_sym_3024 U hU _ _ fun j _ => aux_lem_15667 hy,
    sum_mem_of_finset_lem aux_sym_3024 U hU _ _ fun i _ => sum_mem_of_finset_lem aux_sym_3024 U hU _ _ fun j hj =>
      norm_log_lem_4 aux_sym_3024 hU hy (Finset.ne_of_mem_erase hj).symm, ?_⟩
  funext x
  simp only [aux_sym_153, Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]

private theorem aux_lem_27658 {U : aux_sym_2191 X n} {y : X → AuxStruct22 (d + 2)} (hy : U.continuousDef_25 y) : U.Le 0 (aux_sym_153 y) := by
  refine ⟨∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, Real.log 2, fun x _ => ?_⟩
  simp only [Pi.zero_apply, aux_sym_153, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
    norm_log_le_lem_2 hy x (Finset.ne_of_mem_erase hj).symm

end h_step_23760

theorem aux_lem_1354 : auxDef_8506 := by
  intro l n d X _ U y hU hy
  have aux_sym_3024 := l.aux_sym_11016
  refine ⟨aux_lem_15667 hy, aux_lem_4798 aux_sym_3024 hU hy, aux_lem_27658 hy,
    fun V J h_step_16585 => ⟨hy.1, hy.2.1, fun i => h_step_16585.2.2.2.1 _ (hy.2.2 i)⟩,
    fun E => ⟨continuous_fst.comp continuous_subtype_val, aux_lem_27618 U hy E⟩, ?_⟩
  intro X' _ π e hπ h_step_38609
  refine ⟨⟨hy.1.comp h_step_38609, fun x => hy.2.1 (π x), fun i => (l.cover n X X' U π e hU hπ).2.2.2.1 _ (hy.2.2 i)⟩, ?_⟩
  rintro E ⟨E₀, ι, h_step_47313, h_step_17100, hinj⟩
  refine ⟨cardDef_136 E₀ E, fun z => ⟨(ι z.1.1, z.1.2), (h_step_17100 z.1.1).trans z.2⟩, ?_, fun z => h_step_17100 z.1.1, ?_⟩
  · exact (((h_step_47313.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  · intro z w h
    have h_step_36406 : π z.1.1 = π w.1.1 := congrArg Prod.fst h
    have hzw := congrArg Prod.snd h
    have hι : ι z.1.1 = ι w.1.1 := congrArg (fun p : (cardDef_136 E₀ E).E => p.1.1) hzw
    have hE : z.1.2 = w.1.2 := congrArg (fun p : (cardDef_136 E₀ E).E => p.1.2) hzw
    exact Subtype.ext (Prod.ext (hinj (Prod.ext h_step_36406 hι)) hE)

end aux_sym_5167.aux_sym_7962.aux_sym_116
