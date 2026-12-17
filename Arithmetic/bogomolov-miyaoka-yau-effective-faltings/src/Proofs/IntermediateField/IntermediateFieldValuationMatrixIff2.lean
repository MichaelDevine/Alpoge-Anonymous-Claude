import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_8120

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem aux_iff_lem_1921 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : aux_sym_6360 x ≤ aux_sym_6360 y ↔ y ≤ x := by
  unfold aux_sym_6360
  rw [neg_le_neg_iff, Real.log_le_log_iff (by exact_mod_cast hy) (by exact_mod_cast hx)]
  exact NNReal.coe_le_coe

theorem eq_of_nnreal_lem_11 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) (h : aux_sym_6360 x = aux_sym_6360 y) : x = y :=
  le_antisymm ((aux_iff_lem_1921 hy hx).1 h.ge) ((aux_iff_lem_1921 hx hy).1 h.le)

theorem eq_of_nnreal_lem_339 {x : ℝ≥0} (hx : 0 < x) : aux_sym_6360 (max 1 x) = min 0 (aux_sym_6360 x) := by
  rcases le_total 1 x with h | h
  · rw [max_eq_right h, min_eq_right]
    simpa [aux_sym_1385] using (aux_iff_lem_1921 hx one_pos).2 h
  · rw [max_eq_left h, aux_sym_1385, min_eq_left]
    simpa [aux_sym_1385] using (aux_iff_lem_1921 one_pos hx).2 h

theorem aux_eq_lem_9600 {N : AuxNs345 L t} {b b' : aux_sym_3292 L t} (h : aux_sym_3292.aux_sym_7859 N b b') :
    b.aux_sym_303 N = b'.aux_sym_303 N := by
  unfold aux_sym_3292.aux_sym_303
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

theorem aux_lem_14903 (N : AuxNs345 L t) : t ∈ N.1 :=
  N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩

theorem le_of_valuation_submodule_lem_2 (N : AuxNs345 L t) (b : Valuation Ω ℝ≥0) (hb : ∀ c : L, b (algebraMap L Ω c) ≤ 1)
    (S : Finset N.1) {f : N.1} (hf : f ∈ Submodule.span L (S : Set N.1)) :
    b f ≤ S.sup fun a => b a := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact Finset.le_sup (f := fun a : N.1 => b a) hx
  | zero => simp
  | add x y _ _ hx hy =>
    calc b ((x + y : N.1) : Ω) = b ((x : Ω) + y) := rfl
      _ ≤ max (b x) (b y) := b.map_add _ _
      _ ≤ _ := max_le hx hy
  | smul c x _ hx =>
    calc b ((c • x : N.1) : Ω) = b (algebraMap L Ω c * x) := by
          rw [← Algebra.smul_def]; rfl
      _ = b (algebraMap L Ω c) * b x := b.map_mul _ _
      _ ≤ 1 * b x := mul_le_mul_of_nonneg_right (hb c) zero_le
      _ = b x := one_mul _
      _ ≤ _ := hx


theorem intermediate_field_eq_lem_10 (_h : AuxNs311 L t) :
    IntermediateField.adjoin L {(⟨t, aux_lem_14903 AuxNs345.aux_decl_417⟩ : (AuxNs345.aux_decl_417 : AuxNs345 L t).1)} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : (y : Ω) ∈ (⊥ : IntermediateField L⟮t⟯ Ω) := y.2
  rw [IntermediateField.mem_bot] at hy
  obtain ⟨x, hx⟩ := hy
  let ι : (AuxNs345.aux_decl_417 : AuxNs345 L t).1 →ₐ[L] Ω :=
    { toRingHom := (AuxNs345.aux_decl_417 : AuxNs345 L t).1.val.toRingHom, commutes' := fun _ => rfl }
  have aux_sym_5060 := IntermediateField.adjoin_map L
    {(⟨t, aux_lem_14903 AuxNs345.aux_decl_417⟩ : (AuxNs345.aux_decl_417 : AuxNs345 L t).1)} ι
  rw [Set.image_singleton] at aux_sym_5060
  have hx' : (y : Ω) ∈ IntermediateField.adjoin L {ι ⟨t, aux_lem_14903 AuxNs345.aux_decl_417⟩} := by
    rw [← hx]
    change (x : Ω) ∈ IntermediateField.adjoin L {t}
    exact x.2
  rw [← aux_sym_5060, IntermediateField.mem_map] at hx'
  obtain ⟨z, hz, hzy⟩ := hx'
  have : z = y := Subtype.ext (show (z : Ω) = y from hzy)
  exact this ▸ hz

theorem aux_lem_21054 (aux_sym_6199 : AuxStruct41) (h : AuxNs311 L t) :
    AuxNs46 (fun b : aux_sym_3292 L t => aux_sym_6360 (max 1 (b.1 t))) ∧
      aux_sym_181 (fun b : aux_sym_3292 L t => aux_sym_6360 (max 1 (b.1 t))) = -1 := by
  have aux_sym_9774 := aux_sym_6199.aux_sym_5298 h
  have aux_sym_5538 := aux_sym_6199.aux_sym_5632
  obtain ⟨hc, π, -, -, hlg, hψ, -⟩ := aux_sym_9774.aux_sym_7738 AuxNs345.aux_decl_417
  let _ := hc
  have ht : t ≠ 0 := fun e => h.trans (e ▸ isAlgebraic_zero)
  set t0 : (AuxNs345.aux_decl_417 : AuxNs345 L t).1 := ⟨t, aux_lem_14903 _⟩ with h_step_12915
  have aux_sym_9449 : t0 ≠ 0 := fun e => ht (congrArg Subtype.val e)
  have hnc : ∀ c : L, t0 ≠ algebraMap L (AuxNs345.aux_decl_417 : AuxNs345 L t).1 c := by
    intro c e
    have e' : t = algebraMap L Ω c := congrArg Subtype.val e
    exact h.trans (e' ▸ isAlgebraic_algebraMap c)
  let ψ : aux_sym_9762 L (AuxNs345.aux_decl_417 : AuxNs345 L t).1 →₀ ℝ :=
    (aux_decl_448 L t0).mapRange (fun n : ℤ => ((min 0 n : ℤ) : ℝ)) (by simp)
  have key : (fun b : aux_sym_3292 L t => aux_sym_6360 (max 1 (b.1 t))) =
      fun b => ψ (π b) * b.aux_sym_303 AuxNs345.aux_decl_417 := by
    funext b
    have hu := (aux_sym_9774.aux_sym_4795 AuxNs345.aux_decl_417 b).1
    have hpos : 0 < b.1 t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ht)
    have e1 : aux_sym_6360 (b.1 t) = (π b).aux_sym_61 t0 * b.aux_sym_303 AuxNs345.aux_decl_417 := hlg b t0
    rw [eq_of_nnreal_lem_339 hpos, e1]
    simp only [ψ, Finsupp.mapRange_apply, aux_sym_171 aux_sym_5538.fld_2726 aux_sym_9449, Int.cast_min, Int.cast_zero]
    rw [min_mul_of_nonneg _ _ hu.le, zero_mul]
  rw [key]
  refine ⟨(hψ ψ).1, ?_⟩
  rw [(hψ ψ).2]
  have hbot : finrank L⟮t⟯ (AuxNs345.aux_decl_417 : AuxNs345 L t).1 = 1 := IntermediateField.finrank_bot
  have hpd := (aux_sym_5538.aux_sym_5160 L _ t0 hnc).2
  rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr (intermediate_field_eq_lem_10 h)] at hpd
  have hsum : ψ.sum (fun _ x => x) = -(((aux_decl_448 L t0).aux_sym_5160 : ℤ) : ℝ) := by
    rw [Finsupp.sum_mapRange_index (by simp)]
    unfold AuxNs84.aux_sym_5160
    simp only [Finsupp.sum, Int.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    have : min 0 ((aux_decl_448 L t0) P) = -max 0 (-(aux_decl_448 L t0) P) := by omega
    rw [this]
    push_cast
    ring
  rw [hsum, hpd, hbot]
  norm_num


theorem aux_lem_9620 (aux_sym_6199 : AuxStruct41) (h : AuxNs311 L t) (φ : aux_sym_3292 L t → ℝ≥0)
    (hφ : ∀ b : aux_sym_3292 L t, ∃ c, c ≠ 0 ∧ φ b = b.1 c) (hS : AuxNs46 fun b => aux_sym_6360 (φ b)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b : aux_sym_3292 L t,
      A.sup b.1 = φ b * max 1 (b.1 t) ^ k := by
  have aux_sym_9774 := aux_sym_6199.aux_sym_5298 h
  have aux_sym_5538 := aux_sym_6199.aux_sym_5632
  obtain ⟨⟨aux_sym_3759, aux_sym_6804⟩, a0, ha0, h_step_37854⟩ := hS
  replace aux_sym_6804 : ∀ b b', aux_sym_3292.aux_sym_7859 aux_sym_3759 b b' → aux_sym_6360 (φ b) = aux_sym_6360 (φ b') := aux_sym_6804
  replace h_step_37854 : ∀ b : aux_sym_3292 L t, b.1 a0 = 1 → aux_sym_6360 (φ b) = 0 := h_step_37854
  obtain ⟨s0, hs0⟩ := aux_sym_9774.finite aux_sym_3759 (fun b => aux_sym_6360 (φ b) = 0) ⟨a0, ha0, h_step_37854⟩
  choose c hc0 hc using hφ
  obtain ⟨N, h_step_13616, h_step_38299, h_step_48906⟩ := aux_sym_9774.level aux_sym_3759 (s0.image c)
  have _ := h.closed
  have _ := h.alg
  have _ : Normal L⟮t⟯ Ω := Normal.mk fun x => IsAlgClosed.splits _
  have _ := h_step_48906
  have hnorm : ∀ σ : N.1 →ₐ[L⟮t⟯] Ω, σ.fieldRange ≤ N.1 :=
    IntermediateField.normal_iff_forall_fieldRange_le.mp inferInstance
  have h_step_29951 : ∀ b, 0 < φ b := fun b => by
    rw [hc b]; exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hc0 b))
  have hint : ∀ b : aux_sym_3292 L t, ∃ n : ℤ, aux_sym_6360 (φ b) = n * b.aux_sym_303 N := by
    intro b
    rcases hs0 b with h0 | ⟨b', hb', h_step_44515⟩
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨γ, hγ⟩ := aux_sym_9774.conj aux_sym_3759 b b' h_step_44515
      have hc' : c b' ∈ N.1 := h_step_38299 _ (Finset.mem_image_of_mem c hb')
      let σ : N.1 →ₐ[L⟮t⟯] Ω := ((γ.restrictScalars L⟮t⟯).toAlgHom).comp N.1.val
      have hmem : γ (c b') ∈ N.1 := hnorm σ (AlgHom.mem_fieldRange.2 ⟨⟨c b', hc'⟩, rfl⟩)
      obtain ⟨n, hn⟩ := (aux_sym_9774.aux_sym_4795 N b).2.2 _ hmem
      refine ⟨n, ?_⟩
      rw [aux_sym_6804 b b' h_step_44515, hc b', hγ (c b'), hn]
  obtain ⟨h_step_8070, π, hπ, h_step_4737, hlg, -, -⟩ := aux_sym_9774.aux_sym_7738 N
  let _ := h_step_8070
  have ht : t ≠ 0 := fun e => h.trans (e ▸ isAlgebraic_zero)
  set aux_sym_10779 : N.1 := ⟨t, aux_lem_14903 N⟩ with h_step_25053
  have h_step_10498 : aux_sym_10779 ≠ 0 := fun e => ht (congrArg Subtype.val e)
  have hnc : ∀ c : L, aux_sym_10779 ≠ algebraMap L N.1 c := by
    intro c e
    have e' : t = algebraMap L Ω c := congrArg Subtype.val e
    exact h.trans (e' ▸ isAlgebraic_algebraMap c)
  obtain ⟨hfin, hpd⟩ := aux_sym_5538.aux_sym_5160 L N.1 aux_sym_10779 hnc
  have hp1 : 1 ≤ (finrank (IntermediateField.adjoin L {aux_sym_10779}) N.1 : ℤ) := by
    have := Module.finrank_pos (R := IntermediateField.adjoin L {aux_sym_10779}) (M := N.1)
    omega
  let Pinf : AuxNs84 L N.1 := (aux_decl_448 L aux_sym_10779).mapRange (fun n => max 0 (-n)) (by simp)
  have hPdeg : Pinf.aux_sym_377 = finrank (IntermediateField.adjoin L {aux_sym_10779}) N.1 := by
    rw [← hpd]
    unfold AuxNs84.aux_sym_377 AuxNs84.aux_sym_5160
    rw [Finsupp.sum_mapRange_index (by simp)]
  have h_step_4562 : ∀ P, Pinf P = max 0 (-(P.aux_sym_61 aux_sym_10779)) := fun P => by
    simp [Pinf, aux_sym_171 aux_sym_5538.fld_2726 h_step_10498]
  choose aux_sym_9583 h_step_29513 using hπ
  choose aux_sym_8061 h_step_38524 using fun P => hint (aux_sym_9583 P)
  obtain ⟨s, hs⟩ := aux_sym_9774.finite N (fun b => aux_sym_6360 (φ b) = 0) ⟨a0, ha0, h_step_37854⟩
  have hsupp : (Function.support fun P => -aux_sym_8061 P).Finite := by
    refine (s.image π).finite_toSet.subset ?_
    intro P hP
    simp only [Function.mem_support, ne_eq, neg_eq_zero] at hP
    rcases hs (aux_sym_9583 P) with h0 | ⟨b', hb', aux_sym_4595⟩
    · exfalso
      have e := h_step_38524 P
      rw [h0] at e
      rcases mul_eq_zero.1 e.symm with e2 | e2
      · exact hP (by exact_mod_cast e2)
      · exact (aux_sym_9774.aux_sym_4795 N (aux_sym_9583 P)).1.ne' e2
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨b', hb', by rw [← (h_step_4737 _ _).2 aux_sym_4595, h_step_29513]⟩)
  let aux_sym_5432 : AuxNs84 L N.1 := AuxNs84.auxDef_165 fun P => -aux_sym_8061 P
  have h_step_4308 : ∀ P, aux_sym_5432 P = -aux_sym_8061 P := AuxNs84.aux_eq_lem_7444 _ hsupp
  have aux_sym_1515 : ∀ b, aux_sym_6360 (φ b) = aux_sym_8061 (π b) * b.aux_sym_303 N := by
    intro b
    have aux_sym_4595 : aux_sym_3292.aux_sym_7859 N (aux_sym_9583 (π b)) b := (h_step_4737 _ _).1 (h_step_29513 _)
    rw [← aux_eq_lem_9600 aux_sym_4595, ← h_step_38524, aux_sym_6804 _ _ fun a ha => aux_sym_4595 a (h_step_13616 ha)]
  refine ⟨(2 * (aux_sym_2928 L N.1 : ℤ) - aux_sym_5432.aux_sym_377).toNat, fun k hk => ?_⟩
  let D : AuxNs84 L N.1 := aux_sym_5432 + (k : ℤ) • Pinf
  have aux_sym_8921 : 2 * (aux_sym_2928 L N.1 : ℤ) ≤ D.aux_sym_377 := by
    have e : D.aux_sym_377 = aux_sym_5432.aux_sym_377 + k * Pinf.aux_sym_377 := by
      rw [AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692]
    have h1 := Int.self_le_toNat (2 * (aux_sym_2928 L N.1 : ℤ) - aux_sym_5432.aux_sym_377)
    have h2 : ((2 * (aux_sym_2928 L N.1 : ℤ) - aux_sym_5432.aux_sym_377).toNat : ℤ) ≤ k := by exact_mod_cast hk
    rw [e, hPdeg]
    nlinarith
  have hD : ∀ b, aux_sym_6360 (φ b * max 1 (b.1 t) ^ k) = -(D (π b)) * b.aux_sym_303 N := by
    intro b
    have hu := (aux_sym_9774.aux_sym_4795 N b).1
    have hpos : 0 < b.1 t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ht)
    have e1 : aux_sym_6360 (b.1 t) = (π b).aux_sym_61 aux_sym_10779 * b.aux_sym_303 N := hlg b aux_sym_10779
    rw [aux_lem_10854 (h_step_29951 b).ne' (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne',
      aux_lem_27474, eq_of_nnreal_lem_339 hpos, e1, aux_sym_1515 b]
    simp only [D, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h_step_4308, h_step_4562]
    rcases le_total 0 ((π b).aux_sym_61 aux_sym_10779) with ho | ho
    · rw [min_eq_left (mul_nonneg (by exact_mod_cast ho) hu.le), max_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ho) hu.le),
        max_eq_right (by omega)]
      push_cast
      ring
  have _ := aux_sym_5538.fld_1753 L N.1 D
  obtain ⟨S, h_step_53547⟩ := (Submodule.fg_iff_finiteDimensional (aux_sym_2217 L D)).2 inferInstance
  refine ⟨S.image fun x : N.1 => (x : Ω), fun b => ?_⟩
  have hbc : ∀ c : L, b.1 (algebraMap L Ω c) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (b.2.1 c hc).le
  have hT : 0 < φ b * max 1 (b.1 t) ^ k :=
    mul_pos (h_step_29951 b) (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
  have hu := (aux_sym_9774.aux_sym_4795 N b).1
  rw [Finset.sup_image]
  apply le_antisymm
  · refine Finset.sup_le fun a ha => ?_
    have h_step_4123 : a ∈ aux_sym_2217 L D := h_step_53547 ▸ Submodule.subset_span ha
    show b.1 (a : Ω) ≤ _
    by_cases hz : a = 0
    · simp [hz]
    · have aux_sym_1561 := ((aux_sym_5538.aux_sym_3971 L N.1 D a).1 h_step_4123 (π b)).resolve_left hz
      have h_step_39571 : 0 < b.1 a :=
        pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 fun e => hz (Subtype.ext e))
      refine (aux_iff_lem_1921 hT h_step_39571).1 ?_
      rw [hD b, hlg b a]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_1561) hu.le
  · have hnb := aux_sym_5538.fld_2718 L N.1 D (π b) aux_sym_8921
    have hle : aux_sym_2217 L (D - Finsupp.single (π b) 1) ≤ aux_sym_2217 L D := aux_le_lem_9854 aux_sym_5538.aux_sym_3971 fun Q => by
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hnot : ¬ aux_sym_2217 L D ≤ aux_sym_2217 L (D - Finsupp.single (π b) 1) := fun h' => by
      rw [le_antisymm hle h'] at hnb
      omega
    obtain ⟨f, h_step_9062, aux_sym_875⟩ := SetLike.not_le_iff_exists.1 hnot
    have aux_sym_3593 : f ∈ Submodule.span L (S : Set N.1) := h_step_53547 ▸ h_step_9062
    rw [aux_sym_5538.aux_sym_3971] at h_step_9062 aux_sym_875
    push Not at aux_sym_875
    obtain ⟨Q, hQ⟩ := aux_sym_875
    have hQP : Q = π b := by
      by_contra aux_sym_8036
      apply hQ
      have e : (D - Finsupp.single (π b) 1 : AuxNs84 L N.1) Q = D Q := by
        simp [Ne.symm aux_sym_8036]
      rw [e]
      exact h_step_9062 Q
    rw [hQP] at hQ
    have e : (D - Finsupp.single (π b) 1 : AuxNs84 L N.1) (π b) = D (π b) - 1 := by simp
    rw [e] at hQ
    unfold aux_sym_9762.aux_decl_218 at hQ
    push Not at hQ
    obtain ⟨aux_sym_706, hflt⟩ := hQ
    have hfge : -(D (π b)) ≤ (π b).aux_sym_61 f := (h_step_9062 (π b)).resolve_left aux_sym_706
    have h_step_2091 : (π b).aux_sym_61 f = -(D (π b)) := by omega
    have h_step_34814 : 0 < b.1 f :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 fun e => aux_sym_706 (Subtype.ext e))
    have hbf : b.1 f = φ b * max 1 (b.1 t) ^ k :=
      eq_of_nnreal_lem_11 h_step_34814 hT (by rw [hlg b f, hD b, h_step_2091]; push_cast; ring)
    rw [← hbf]
    exact le_of_valuation_submodule_lem_2 N b.1 hbc S aux_sym_3593

end aux_sym_8120

theorem aux_sym_8120 : auxDef_11206 := by
  intro aux_sym_6199 L Ω _ _ _ t h
  obtain ⟨h1, h2⟩ := aux_sym_8120.aux_lem_21054 aux_sym_6199 h
  exact ⟨h1, h2, fun φ hφ hS => aux_sym_8120.aux_lem_9620 aux_sym_6199 h φ hφ hS⟩

end aux_sym_5167.AuxNs6225.AuxNs36
