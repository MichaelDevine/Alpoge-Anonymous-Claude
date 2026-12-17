import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair.AuxNs4314

open IntermediateField Polynomial
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem lt_of_nnreal_lem_19 {x : ℝ≥0} (h : aux_sym_6360 x < 0) : 1 < x := by
  by_contra hx
  have : Real.log x ≤ 0 := Real.log_nonpos x.2 (by exact_mod_cast not_lt.1 hx)
  simp only [aux_sym_6360] at h
  linarith

theorem lt_of_nnreal_lem_12 {x : ℝ≥0} (h : 0 < aux_sym_6360 x) : x < 1 := by
  by_contra hx
  have : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast not_lt.1 hx)
  simp only [aux_sym_6360] at h
  linarith

theorem aux_lem_29680 (N : AuxNs345 L t) {x : Ω} (hx : x ∈ L⟮t⟯) : x ∈ N.1 :=
  N.1.algebraMap_mem ⟨x, hx⟩

theorem mem_of_intermediate_field_lem_5 {x : Ω} (hx : x ∈ (⊥ : IntermediateField L⟮t⟯ Ω)) : x ∈ L⟮t⟯ := by
  obtain ⟨y, rfl⟩ := mem_bot.1 hx
  exact y.2

theorem eq_of_alg_hom_lem_217 (σ : Ω ≃ₐ[L⟮t⟯] Ω) {x : Ω} (hx : x ∈ L⟮t⟯) : σ x = x :=
  σ.commutes ⟨x, hx⟩

theorem alg_hom_le_lem (b : aux_sym_3292 L t) (a : L) : b.1 (algebraMap L Ω a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (b.2.1 a h).le

theorem alg_hom_eq_lem_283 (b : aux_sym_3292 L t) (a : L) : ∃ n : ℤ, aux_sym_6360 (b.1 (t - algebraMap L Ω a)) = n := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · refine ⟨-1, ?_⟩
    have hlt : b.1 (algebraMap L Ω a) < b.1 t :=
      lt_of_le_of_lt (alg_hom_le_lem b a) (lt_of_nnreal_lem_19 (by rw [h]; norm_num))
    have e : b.1 (t - algebraMap L Ω a) = b.1 t := by
      apply Valuation.map_eq_of_sub_lt
      rw [sub_sub_cancel_left, Valuation.map_neg]
      exact hlt
    rw [e, h]
    norm_num
  · by_cases hac : a = c
    · exact ⟨1, by rw [hac, hc]; norm_num⟩
    · refine ⟨0, ?_⟩
      have h1 : b.1 (algebraMap L Ω (c - a)) = 1 := b.2.1 _ (sub_ne_zero.mpr (Ne.symm hac))
      have hlt : b.1 (t - algebraMap L Ω c) < 1 := lt_of_nnreal_lem_12 (by rw [hc]; norm_num)
      have e : b.1 (t - algebraMap L Ω a) = b.1 (algebraMap L Ω (c - a)) := by
        apply Valuation.map_eq_of_sub_lt
        rw [h1]
        convert hlt using 2
        rw [map_sub]
        ring
      rw [e, h1, aux_sym_1385]
      norm_num

theorem aeval_eq_of_poly_lem_30 (hB : AuxNs311 L t) (b : aux_sym_3292 L t) (p : L[X]) :
    ∃ n : ℤ, aux_sym_6360 (b.1 (aeval t p)) = n := by
  have := hB.fld_2584
  have ht : ∀ a : L, t - algebraMap L Ω a ≠ 0 := fun a h =>
    hB.trans (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have hp : aeval t p = algebraMap L Ω p.leadingCoeff *
      (p.roots.map fun a => t - algebraMap L Ω a).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree]
    simp [map_multiset_prod, Multiset.map_map]
  have hs : ∀ s : Multiset L, (s.map fun a => t - algebraMap L Ω a).prod ≠ 0 ∧
      ∃ n : ℤ, aux_sym_6360 (b.1 (s.map fun a => t - algebraMap L Ω a).prod) = n := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact ⟨by simp, 0, by simp [aux_sym_1385]⟩
    | cons a s ih =>
      obtain ⟨h0, n, hn⟩ := ih
      obtain ⟨k, hk⟩ := alg_hom_eq_lem_283 b a
      refine ⟨by simpa using mul_ne_zero (ht a) h0, k + n, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
        aux_lem_10854 ((Valuation.ne_zero_iff _).2 (ht a)) ((Valuation.ne_zero_iff _).2 h0), hk, hn]
      push_cast
      ring
  obtain ⟨h0, n, hn⟩ := hs p.roots
  by_cases hl : p.leadingCoeff = 0
  · exact ⟨0, by rw [hp, hl, map_zero, zero_mul, map_zero, aux_sym_3619]; simp⟩
  · refine ⟨n, ?_⟩
    rw [hp, map_mul, b.2.1 _ hl, one_mul, hn]

theorem aux_eq_lem_5094 (hB : AuxNs311 L t) (b : aux_sym_3292 L t) {x : Ω} (hx : x ∈ L⟮t⟯) :
    ∃ n : ℤ, aux_sym_6360 (b.1 x) = n := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff L x).1 hx
  obtain ⟨m, hm⟩ := aeval_eq_of_poly_lem_30 hB b r
  obtain ⟨n, hn⟩ := aeval_eq_of_poly_lem_30 hB b s
  by_cases hr : aeval t r = 0
  · exact ⟨0, by simp [hr, aux_sym_3619]⟩
  by_cases hs : aeval t s = 0
  · exact ⟨0, by simp [hs, aux_sym_3619]⟩
  refine ⟨m - n, ?_⟩
  rw [div_eq_mul_inv, map_mul, map_inv₀,
    aux_lem_10854 ((Valuation.ne_zero_iff _).2 hr) (inv_ne_zero ((Valuation.ne_zero_iff _).2 hs)), aux_eq_lem_503, hm, hn]
  push_cast
  ring

theorem aux_le_lem_7977 (N : AuxNs345 L t) (b : aux_sym_3292 L t) : b.aux_sym_303 N ≤ 1 := by
  have ht : t ∈ L⟮t⟯ := mem_adjoin_simple_self L t
  have hmem : ∃ w ∈ N.1, aux_sym_6360 (b.1 w) = 1 := by
    rcases b.2.2 with h | ⟨c, hc⟩
    · exact ⟨t⁻¹, aux_lem_29680 N (inv_mem ht), by rw [map_inv₀, aux_eq_lem_503, h]; norm_num⟩
    · exact ⟨t - algebraMap L Ω c, aux_lem_29680 N (sub_mem ht (IntermediateField.algebraMap_mem _ c)), hc⟩
  obtain ⟨w, hw, h1⟩ := hmem
  exact csInf_le ⟨0, fun s hs => hs.1.le⟩ ⟨one_pos, w, hw, h1⟩

theorem aux_eq_lem_9600 (N : AuxNs345 L t) {b b' : aux_sym_3292 L t} (h : aux_sym_3292.aux_sym_7859 N b b') :
    b.aux_sym_303 N = b'.aux_sym_303 N := by
  have e : ∀ w ∈ N.1, aux_sym_6360 (b.1 w) = aux_sym_6360 (b'.1 w) := fun w hw => by rw [h w hw]
  simp only [aux_sym_3292.aux_sym_303]
  congr 1
  ext s
  exact and_congr_right fun _ =>
    ⟨fun ⟨w, hw, hs⟩ => ⟨w, hw, (e w hw).symm.trans hs⟩, fun ⟨w, hw, hs⟩ => ⟨w, hw, (e w hw).trans hs⟩⟩

theorem aux_eq_lem_911 (hB : AuxNs311 L t) (hM : GaloisFinrankAlgHomStruct L t) (N : AuxNs345 L t) (hN : N.1 = ⊥)
    (b : aux_sym_3292 L t) : b.aux_sym_303 N = 1 := by
  obtain ⟨hpos, ⟨w, hw, h_step_45958⟩, -⟩ := hM.aux_sym_4795 N b
  obtain ⟨n, hn⟩ := aux_eq_lem_5094 hB b (mem_of_intermediate_field_lem_5 (hN ▸ hw))
  have aux_sym_1930 : (0 : ℝ) < n := by rw [← hn, h_step_45958]; exact hpos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast aux_sym_1930)
  exact le_antisymm (aux_le_lem_7977 N b) (by rw [← h_step_45958, hn]; exact hn1)

theorem aux_sym_8042 : Module.IsTorsionFree L⟮t⟯ Ω :=
  Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun h => (map_eq_zero _).1 h) id

theorem aux_lem_415 (hB : AuxNs311 L t) : Normal L⟮t⟯ Ω := by
  have := aux_sym_8042 (L := L) (t := t)
  have : IsAlgClosure L⟮t⟯ Ω := ⟨hB.closed, hB.alg⟩
  exact IsAlgClosure.normal _ _

theorem aux_sym_3738 (hB : AuxNs311 L t) (M : AuxNs345 L t) (hG : IsGalois L⟮t⟯ M.1)
    (σ : Ω ≃ₐ[L⟮t⟯] Ω) {x : Ω} (hx : x ∈ M.1) : σ x ∈ M.1 := by
  have := aux_lem_415 hB
  exact (normal_iff_forall_map_le'.1 hG.to_normal σ) ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

theorem aux_lem_19815 (hM : GaloisFinrankAlgHomStruct L t) {ι : Type} (s : Finset ι) (p : ι → aux_sym_3292 L t → Prop)
    (h : ∀ i ∈ s, AuxNs1717 (p i)) : AuxNs1717 fun b => ∀ i ∈ s, p i b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ i hi => by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨c, hc, hp⟩ := hM.both _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨c, hc, fun b hb i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [(hp b hb).1, (hp b hb).2 i hi]

theorem eq_of_alg_hom_lem_128 (N : AuxNs345 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) {b : aux_sym_3292 L t}
    (h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) : auxDef_11864 N σ b = b.aux_sym_303 N := by
  classical
  rw [auxDef_11864, ite_eq_left_iff]
  exact fun hn => absurd h hn

theorem eq_zero_of_alg_hom_lem_44 (N : AuxNs345 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) {b : aux_sym_3292 L t}
    (h : ¬∀ c ∈ N.1, b.1 (σ c) = b.1 c) : auxDef_11864 N σ b = 0 := by
  classical
  rw [auxDef_11864, ite_eq_right_iff]
  exact fun hp => absurd hp h

theorem eq_zero_of_alg_hom_lem_2 (hM : GaloisFinrankAlgHomStruct L t) (N : AuxNs345 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (hσ : ∃ c ∈ N.1, σ c ≠ c) : AuxNs1717 fun b => auxDef_11864 N σ b = 0 := by
  obtain ⟨c, hc, aux_sym_8036⟩ := hσ
  have hc0 : c ≠ 0 := by rintro rfl; exact aux_sym_8036 (map_zero σ)
  obtain ⟨a, ha, hp⟩ := hM.both (fun b => b.1 c ≤ 1) (fun b => b.1 (σ c - c) = 1)
    ⟨c, hc0, fun b hb => hb.le⟩ ⟨σ c - c, sub_ne_zero.mpr aux_sym_8036, fun b hb => hb⟩
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := hp b hb
  refine eq_zero_of_alg_hom_lem_44 N σ fun aux_sym_3246 => ?_
  obtain ⟨l, hl⟩ := hM.residue b c h1
  have hlt : algebraMap L Ω l ∈ L⟮t⟯ := IntermediateField.algebraMap_mem _ l
  have h3 : b.1 (σ c - algebraMap L Ω l) < 1 := by
    rw [← eq_of_alg_hom_lem_217 σ hlt, ← map_sub, aux_sym_3246 _ (sub_mem hc (aux_lem_29680 N hlt))]
    exact hl
  have e : σ c - c = (σ c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by ring
  have h4 : b.1 (σ c - c) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 hl)
  rw [h2] at h4
  exact lt_irrefl _ h4

theorem eq_of_alg_hom_lem_235 (hB : AuxNs311 L t) (hM : GaloisFinrankAlgHomStruct L t) (N : AuxNs345 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) :
    ∃ N' : AuxNs345 L t, ∀ b b', aux_sym_3292.aux_sym_7859 N' b b' → auxDef_11864 N σ b = auxDef_11864 N σ b' := by
  obtain ⟨M, hNM, -, hG⟩ := hM.level N ∅
  refine ⟨M, fun b b' hs => ?_⟩
  have key : (∀ c ∈ N.1, b.1 (σ c) = b.1 c) ↔ ∀ c ∈ N.1, b'.1 (σ c) = b'.1 c :=
    forall₂_congr fun c hc => by rw [hs c (hNM hc), hs _ (aux_sym_3738 hB M hG σ (hNM hc))]
  by_cases h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · rw [eq_of_alg_hom_lem_128 N σ h, eq_of_alg_hom_lem_128 N σ (key.1 h)]
    exact aux_eq_lem_9600 N fun a ha => hs a (hNM ha)
  · rw [eq_zero_of_alg_hom_lem_44 N σ h, eq_zero_of_alg_hom_lem_44 N σ (mt key.2 h)]

theorem of_alg_hom_lem_210 (hB : AuxNs311 L t) (hM : GaloisFinrankAlgHomStruct L t) (N : AuxNs345 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (hσ : ∃ c ∈ N.1, σ c ≠ c) : AuxNs46 (auxDef_11864 N σ) :=
  ⟨eq_of_alg_hom_lem_235 hB hM N σ, eq_zero_of_alg_hom_lem_2 hM N σ hσ⟩

theorem le_of_alg_hom_lem_16 (hM : GaloisFinrankAlgHomStruct L t) (N : AuxNs345 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : aux_sym_3292 L t) :
    0 ≤ auxDef_11864 N σ b := by
  by_cases h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · rw [eq_of_alg_hom_lem_128 N σ h]
    exact (hM.aux_sym_4795 N b).1.le
  · rw [eq_zero_of_alg_hom_lem_44 N σ h]

end aux_sym_5167.AuxNs6291.Pair.AuxNs4314
