import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291

open IntermediateField
open scoped NNReal

namespace IntermediateFieldValuationNs19

theorem aux_le_lem_9167 {x : ℝ≥0} (h : x ≤ 1) : 0 ≤ aux_sym_6360 x := by
  simp only [aux_sym_6360, Left.nonneg_neg_iff]
  exact Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast h)

theorem aux_lt_lem_1086 {x : ℝ≥0} (h : 1 < x) : aux_sym_6360 x < 0 := by
  have := Real.log_pos (by exact_mod_cast h : (1 : ℝ) < x)
  simp only [aux_sym_6360]
  linarith

theorem lt_of_nnreal_lem_12 {x : ℝ≥0} (h : 0 < aux_sym_6360 x) : x < 1 := by
  by_contra h'
  have := Real.log_nonneg (by exact_mod_cast not_lt.mp h' : (1 : ℝ) ≤ x)
  simp only [aux_sym_6360] at h
  linarith

theorem eq_of_nnreal_lem_11 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : aux_sym_6360 x = aux_sym_6360 y) : x = y := by
  simp only [aux_sym_6360, neg_inj] at h
  exact NNReal.coe_injective (Real.log_injOn_pos (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)))
    (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy))) h)

theorem aux_eq_lem_2543 (x : ℝ≥0) (n : ℤ) : aux_sym_6360 (x ^ n) = n * aux_sym_6360 x := by
  simp only [aux_sym_6360, NNReal.coe_zpow, Real.log_zpow]
  ring

theorem aux_sym_210 {k F : Type} [Field k] [Field F] [Algebra k F] (P : aux_sym_9762 k F) : P.aux_sym_61 0 = 0 := by
  unfold aux_sym_9762.aux_sym_61
  simp only [P.R.zero_mem, ↓reduceIte, Nat.cast_eq_zero]
  unfold aux_sym_9762.localRingDef_6
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem aux_lem_29680 (N : AuxNs345 L t) {a : Ω} (ha : a ∈ L⟮t⟯) : a ∈ N.1 :=
  N.1.algebraMap_mem ⟨a, ha⟩

theorem aux_lem_14903 (N : AuxNs345 L t) : t ∈ N.1 :=
  aux_lem_29680 N (mem_adjoin_simple_self L t)

theorem alg_hom_mem_lem_32 (N : AuxNs345 L t) (c : L) : t - algebraMap L Ω c ∈ N.1 :=
  N.1.sub_mem (aux_lem_14903 N) (aux_lem_29680 N (IntermediateField.algebraMap_mem L⟮t⟯ c))

theorem alg_hom_le_lem_2 (b : aux_sym_3292 L t) (c : L) : b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

theorem le_of_alg_hom_lem_79 (b : aux_sym_3292 L t) (c : L) (h : 0 < aux_sym_6360 (b.1 (t - algebraMap L Ω c))) :
    0 ≤ aux_sym_6360 (b.1 t) := by
  apply aux_le_lem_9167
  calc b.1 t = b.1 ((t - algebraMap L Ω c) + algebraMap L Ω c) := by rw [sub_add_cancel]
    _ ≤ max (b.1 (t - algebraMap L Ω c)) (b.1 (algebraMap L Ω c)) := b.1.map_add _ _
    _ ≤ 1 := max_le (lt_of_nnreal_lem_12 h).le (alg_hom_le_lem_2 b c)

theorem aux_eq_lem_10160 (b : aux_sym_3292 L t) {c c' : L} (h : 0 < aux_sym_6360 (b.1 (t - algebraMap L Ω c)))
    (h' : 0 < aux_sym_6360 (b.1 (t - algebraMap L Ω c'))) : c = c' := by
  by_contra aux_sym_8036
  have h1 : b.1 (algebraMap L Ω (c' - c)) = 1 := b.2.1 _ (sub_ne_zero.mpr (Ne.symm aux_sym_8036))
  have h2 : b.1 (algebraMap L Ω (c' - c)) < 1 := by
    calc b.1 (algebraMap L Ω (c' - c))
        = b.1 ((t - algebraMap L Ω c) - (t - algebraMap L Ω c')) := by rw [map_sub]; congr 1; ring
      _ ≤ max _ _ := b.1.map_sub _ _
      _ < 1 := max_lt (lt_of_nnreal_lem_12 h) (lt_of_nnreal_lem_12 h')
  exact h2.ne h1

theorem aux_lt_lem_979 (b : aux_sym_3292 L t) (N : AuxNs345 L t) : ∃ w ∈ N.1, aux_sym_6360 (b.1 w) < 0 := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · exact ⟨t, aux_lem_14903 N, by rw [h]; norm_num⟩
  · refine ⟨(t - algebraMap L Ω c)⁻¹, N.1.inv_mem (alg_hom_mem_lem_32 N c), ?_⟩
    rw [map_inv₀, aux_eq_lem_503, hc]
    norm_num

def aux_decl_729 (N : AuxNs345 L t) (b : aux_sym_3292 L t) : aux_sym_9762 L N.1 where
  R := (b.1.comap (algebraMap N.1 Ω)).valuationSubring
  alg_hom_fld_13 c := alg_hom_le_lem_2 b c
  ne_top h := by
    obtain ⟨w, hw, hlt⟩ := aux_lt_lem_979 b N
    have hm : (⟨w, hw⟩ : N.1) ∈ (b.1.comap (algebraMap N.1 Ω)).valuationSubring :=
      h ▸ ValuationSubring.mem_top _
    have hle : b.1 w ≤ 1 := hm
    exact (aux_le_lem_9167 hle).not_gt hlt

theorem aux_iff_lem_638 (N : AuxNs345 L t) (b : aux_sym_3292 L t) (a : N.1) :
    a ∈ (aux_decl_729 N b).R ↔ b.1 a ≤ 1 := Iff.rfl

theorem aux_lem_3303 (cl : AuxNs2638) (hb : AuxNs311 L t) (N : AuxNs345 L t) : AuxNs699 L N.1 := by
  have hgen : L⟮AdjoinSimple.gen L t⟯ = ⊤ :=
    (lift_inj _ _).mp (by rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen])
  have : AuxNs699 L L⟮t⟯ := ⟨hb.fld_2584, hb.char, ⟨AdjoinSimple.gen L t,
    (transcendental_algebraMap_iff (algebraMap L⟮t⟯ Ω).injective).mp
      (by rw [AdjoinSimple.algebraMap_gen]; exact hb.trans),
    FiniteDimensional.of_finrank_pos (by rw [finrank_eq_one_iff_eq_top.mpr hgen]; norm_num)⟩⟩
  have := N.2
  exact cl.fld_2813 L L⟮t⟯ N.1

theorem aux_eq_lem_15487 (cl : AuxNs2638) (N : AuxNs345 L t) [AuxNs699 L N.1] (b : aux_sym_3292 L t) (a : N.1)
    (ha : a ≠ 0) : aux_sym_6360 (b.1 a) = (aux_decl_729 N b).aux_sym_61 a * aux_sym_6360 (b.1 (aux_decl_729 N b).aux_sym_350) := by
  set P := aux_decl_729 N b
  have aux_sym_6589 : ∀ x : N.1, b.1 (x : Ω) = (b.1.comap (algebraMap N.1 Ω)) x := fun _ => rfl
  have hz := P.aux_eq_lem_12895 cl.fld_1474
  have h_step_18726 := P.aux_ne_zero_lem_266 cl.fld_1474
  set z := P.aux_sym_350
  set n := P.aux_sym_61 a
  set u : N.1 := a * z ^ (-n) with hu
  have hu0 : u ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ h_step_18726)
  have aux_sym_1189 : P.aux_sym_61 u = 0 := by
    rw [hu, cl.aux_sym_7194 L N.1 P _ _ ha (zpow_ne_zero _ h_step_18726), P.aux_eq_lem_11419 cl.aux_sym_7194 h_step_18726, hz]
    ring
  have hbu : aux_sym_6360 (b.1 u) = 0 := by
    have h1 : 0 ≤ aux_sym_6360 (b.1 u) := aux_le_lem_9167 ((aux_iff_lem_638 N b u).mp
      ((cl.aux_sym_1768 L N.1 P u).mpr ((P.aux_iff_lem_967 hu0).mpr aux_sym_1189.ge)))
    have h2 : 0 ≤ aux_sym_6360 (b.1 (u⁻¹ : N.1)) := aux_le_lem_9167 ((aux_iff_lem_638 N b u⁻¹).mp
      ((cl.aux_sym_1768 L N.1 P u⁻¹).mpr ((P.aux_iff_lem_967 (inv_ne_zero hu0)).mpr
        (by rw [P.aux_eq_lem_15486 cl.aux_sym_7194 hu0, aux_sym_1189, neg_zero]))))
    rw [aux_sym_6589, map_inv₀, ← aux_sym_6589, aux_eq_lem_503] at h2
    linarith
  have hau : a = u * z ^ n := by
    rw [hu, mul_assoc, ← zpow_add₀ h_step_18726, neg_add_cancel, zpow_zero, mul_one]
  have hu1 : b.1 u ≠ 0 := (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hu0)
  have aux_sym_10234 : b.1 z ≠ 0 := (Valuation.ne_zero_iff _).mpr (by exact_mod_cast h_step_18726)
  rw [hau, aux_sym_6589, map_mul, map_zpow₀, ← aux_sym_6589, ← aux_sym_6589, aux_lem_10854 hu1 (zpow_ne_zero _ aux_sym_10234), hbu, aux_eq_lem_2543]
  ring

theorem aux_lt_lem_621 (cl : AuxNs2638) (N : AuxNs345 L t) [AuxNs699 L N.1] (b : aux_sym_3292 L t) :
    0 < aux_sym_6360 (b.1 (aux_decl_729 N b).aux_sym_350) := by
  set P := aux_decl_729 N b
  have aux_sym_6589 : ∀ x : N.1, b.1 (x : Ω) = (b.1.comap (algebraMap N.1 Ω)) x := fun _ => rfl
  have hz := P.aux_eq_lem_12895 cl.fld_1474
  have h_step_18726 := P.aux_ne_zero_lem_266 cl.fld_1474
  have hn : ¬P.aux_decl_218 0 P.aux_sym_350⁻¹ := by
    rw [P.aux_iff_lem_967 (inv_ne_zero h_step_18726), P.aux_eq_lem_15486 cl.aux_sym_7194 h_step_18726, hz]
    norm_num
  have hlt : 1 < b.1 (P.aux_sym_350⁻¹ : N.1) := by
    by_contra h
    exact hn ((cl.aux_sym_1768 L N.1 P _).mp ((aux_iff_lem_638 N b _).mpr (not_lt.mp h)))
  have h := aux_lt_lem_1086 hlt
  rw [aux_sym_6589, map_inv₀, ← aux_sym_6589, aux_eq_lem_503] at h
  linarith

theorem aux_eq_lem_7065 (cl : AuxNs2638) (N : AuxNs345 L t) [AuxNs699 L N.1] (b : aux_sym_3292 L t) :
    b.aux_sym_303 N = aux_sym_6360 (b.1 (aux_decl_729 N b).aux_sym_350) := by
  have hpos := aux_lt_lem_621 cl N b
  apply IsLeast.csInf_eq
  refine ⟨⟨hpos, _, (aux_decl_729 N b).aux_sym_350.2, rfl⟩, ?_⟩
  rintro s ⟨hs, w, hw, rfl⟩
  have hw0 : (⟨w, hw⟩ : N.1) ≠ 0 := by
    intro h0
    have : w = 0 := congrArg Subtype.val h0
    rw [this, map_zero, aux_sym_3619] at hs
    exact lt_irrefl _ hs
  have e : aux_sym_6360 (b.1 w) = _ := aux_eq_lem_15487 cl N b ⟨w, hw⟩ hw0
  rw [e] at hs ⊢
  have ho : 0 < (aux_decl_729 N b).aux_sym_61 ⟨w, hw⟩ := by
    by_contra h
    have : ((aux_decl_729 N b).aux_sym_61 ⟨w, hw⟩ : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp h
    nlinarith
  have h_step_6791 : (1 : ℝ) ≤ (aux_decl_729 N b).aux_sym_61 ⟨w, hw⟩ := by exact_mod_cast ho
  nlinarith

theorem aux_lt_lem_573 (cl : AuxNs2638) (N : AuxNs345 L t) [AuxNs699 L N.1] (b : aux_sym_3292 L t) : 0 < b.aux_sym_303 N := by
  rw [aux_eq_lem_7065 cl N b]
  exact aux_lt_lem_621 cl N b

theorem aux_eq_lem_15719 (cl : AuxNs2638) (N : AuxNs345 L t) [AuxNs699 L N.1] (b : aux_sym_3292 L t) (a : N.1) :
    aux_sym_6360 (b.1 a) = (aux_decl_729 N b).aux_sym_61 a * b.aux_sym_303 N := by
  rw [aux_eq_lem_7065 cl N b]
  by_cases ha : a = 0
  · subst ha
    simp [aux_sym_210, aux_sym_3619]
  · exact aux_eq_lem_15487 cl N b a ha

theorem aux_lt_lem_785 (cl : AuxNs2638) (N : AuxNs345 L t) [AuxNs699 L N.1] {b b' : aux_sym_3292 L t}
    (h : aux_decl_729 N b = aux_decl_729 N b') {a : Ω} (ha : a ∈ N.1) (hp : 0 < aux_sym_6360 (b.1 a)) :
    0 < aux_sym_6360 (b'.1 a) := by
  have e : aux_sym_6360 (b.1 a) = _ := aux_eq_lem_15719 cl N b ⟨a, ha⟩
  have e' : aux_sym_6360 (b'.1 a) = _ := aux_eq_lem_15719 cl N b' ⟨a, ha⟩
  rw [← h] at e'
  have hu := aux_lt_lem_573 cl N b
  rw [e] at hp
  rw [e']
  have ho : 0 < ((aux_decl_729 N b).aux_sym_61 ⟨a, ha⟩ : ℝ) := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  exact mul_pos ho (aux_lt_lem_573 cl N b')

theorem aux_eq_lem_14153 (cl : AuxNs2638) (N : AuxNs345 L t) [AuxNs699 L N.1] {b b' : aux_sym_3292 L t}
    (h : aux_decl_729 N b = aux_decl_729 N b') : b.aux_sym_303 N = b'.aux_sym_303 N := by
  obtain ⟨w, hw, hww, aux_sym_8036⟩ : ∃ w ∈ N.1, aux_sym_6360 (b.1 w) = aux_sym_6360 (b'.1 w) ∧ aux_sym_6360 (b.1 w) ≠ 0 := by
    rcases b.2.2 with h1 | ⟨c1, h1⟩ <;> rcases b'.2.2 with h2 | ⟨c2, h2⟩
    · exact ⟨t, aux_lem_14903 N, h1.trans h2.symm, by rw [h1]; norm_num⟩
    · exfalso
      have := le_of_alg_hom_lem_79 b c2 (aux_lt_lem_785 cl N h.symm (alg_hom_mem_lem_32 N c2) (by rw [h2]; norm_num))
      rw [h1] at this
      norm_num at this
    · exfalso
      have := le_of_alg_hom_lem_79 b' c1 (aux_lt_lem_785 cl N h (alg_hom_mem_lem_32 N c1) (by rw [h1]; norm_num))
      rw [h2] at this
      norm_num at this
    · have hp := aux_lt_lem_785 cl N h (alg_hom_mem_lem_32 N c1) (by rw [h1]; norm_num)
      have hc := aux_eq_lem_10160 b' hp (by rw [h2]; norm_num)
      subst hc
      exact ⟨_, alg_hom_mem_lem_32 N c1, h1.trans h2.symm, by rw [h1]; norm_num⟩
  have e : aux_sym_6360 (b.1 w) = _ := aux_eq_lem_15719 cl N b ⟨w, hw⟩
  have e' : aux_sym_6360 (b'.1 w) = _ := aux_eq_lem_15719 cl N b' ⟨w, hw⟩
  rw [← h] at e'
  have ho : ((aux_decl_729 N b).aux_sym_61 ⟨w, hw⟩ : ℝ) ≠ 0 := by
    intro h0
    rw [e, h0, zero_mul] at aux_sym_8036
    exact aux_sym_8036 rfl
  exact mul_left_cancel₀ ho (e.symm.trans (hww.trans e'))

theorem aux_lem_32674 (cl : AuxNs2638) (N : AuxNs345 L t) [AuxNs699 L N.1] {b b' : aux_sym_3292 L t}
    (h : aux_decl_729 N b = aux_decl_729 N b') : aux_sym_3292.aux_sym_7859 N b b' := by
  intro a ha
  by_cases h0 : a = 0
  · subst h0
    simp
  · have e : aux_sym_6360 (b.1 a) = _ := aux_eq_lem_15719 cl N b ⟨a, ha⟩
    have e' : aux_sym_6360 (b'.1 a) = _ := aux_eq_lem_15719 cl N b' ⟨a, ha⟩
    rw [← h, ← aux_eq_lem_14153 cl N h] at e'
    exact eq_of_nnreal_lem_11 ((Valuation.ne_zero_iff _).mpr h0) ((Valuation.ne_zero_iff _).mpr h0) (e.trans e'.symm)

theorem aux_eq_lem_12905 (N : AuxNs345 L t) [AuxNs699 L N.1] {b b' : aux_sym_3292 L t} (h : aux_sym_3292.aux_sym_7859 N b b') :
    aux_decl_729 N b = aux_decl_729 N b' :=
  aux_sym_9762.aux_eq_lem_15170 (ValuationSubring.ext _ _ fun a => by
    rw [aux_iff_lem_638, aux_iff_lem_638, h a a.2])

end IntermediateFieldValuationNs19

open IntermediateFieldValuationNs19 in
theorem aux_lem_24278 : auxDef_2344 := by
  intro cl hE L Ω _ _ _ t hb N
  have := aux_lem_3303 cl hb N
  refine ⟨this, aux_decl_729 N, ?_, fun b b' => ⟨aux_lem_32674 cl N, aux_eq_lem_12905 N⟩, aux_eq_lem_15719 cl N⟩
  intro P
  obtain ⟨b, h_step_29513⟩ := hE L Ω t hb N P
  exact ⟨b, aux_sym_9762.aux_eq_lem_15170 (ValuationSubring.ext _ _ fun a => (aux_iff_lem_638 N b a).trans (h_step_29513 a))⟩

end aux_sym_5167.AuxNs6291
