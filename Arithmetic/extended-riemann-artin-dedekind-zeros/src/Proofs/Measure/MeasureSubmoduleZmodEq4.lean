module
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasureSubmoduleLinearMap17
public import Proofs.Submodule.SubmoduleLinearMapZmodIff2
public import Proofs.Measure.MeasurePrimeEventuallyEq2
public import Proofs.Submodule.SubmoduleZmodPrime5
public import Proofs.ZMod.ZmodPrimeFinset4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs829.MeasureSubmoduleNs2

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

theorem aux_eq_lem_2083 (v : aux_sym_7019 p m) : aux_decl_292 v (m + 1) = aux_sym_251 v := by
  unfold aux_decl_292
  simp

theorem aux_eq_lem_4179 (v : aux_sym_7019 p m) : aux_decl_292 v 0 = ⊥ := by
  unfold aux_decl_292
  have h : ((p : ZMod (p ^ (m + 1)))) ^ (m + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [h]

theorem aux_lem_6608 (l : ℕ) : AuxStruct11 (1 : aux_sym_2902 p m) (aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m)) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then m + 1 else 0, fun i => by dsimp only; split_ifs <;> omega, Or.inl ?_⟩
  unfold aux_decl_431
  apply le_antisymm
  · refine le_iSup_of_le ⟨l, by omega⟩ ?_
    simp [aux_lem_32901, aux_eq_lem_2083]
  · refine iSup_le fun i => ?_
    by_cases h : (i : ℕ) = l
    · simp [h, aux_lem_32901, aux_eq_lem_2083]
    · simp [h, aux_eq_lem_4179]

theorem aux_lem_32819 (l : ℕ) : AuxStruct11 (1 : aux_sym_2902 p m) (hyp 1 l) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then 0 else m + 1, fun i => by dsimp only; split_ifs <;> omega,
    Or.inr ?_⟩
  unfold aux_decl_431 aux_sym_3399 hyp
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have aux_sym_5033 : i ≠ l := hi
    rcases lt_or_gt_of_ne aux_sym_5033 with h | h
    · refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨i, by omega⟩ ?_)
      simp [aux_sym_5033, aux_lem_32901, aux_eq_lem_2083, Submodule.mem_span_singleton_self]
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, Set.mem_Ici.2 h, rfl⟩)
  · refine sup_le (iSup_le fun i => ?_) (Submodule.span_mono (Set.image_mono fun i hi => ?_))
    · by_cases h : (i : ℕ) = l
      · simp [h, aux_eq_lem_4179]
      · simp only [h, if_false, aux_lem_32901, aux_eq_lem_2083]
        exact (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨i, h, aux_lem_32901 i⟩)
    · simp only [Set.mem_Ici] at hi
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      omega

theorem aux_eq_lem_10749 (k : ℕ →₀ ℤ) : (X.aux_decl_439 k).aux_sym_9054 = X.C.aux_sym_5807 (-((X.aux_lem_16681 k).mem.toLp (aux_sym_4249.AuxNs4096.aux_sym_378 k))) := rfl

theorem nnreal_finsupp_eq_lem_2 (l n : ℕ) :
    (X.aux_decl_439 (Finsupp.single l (n : ℤ))).aux_sym_9054 = (n : ℝ≥0) • X.ζ (hyp 1 l) := by
  have aux_sym_8385 : aux_sym_4249.AuxNs4096.aux_sym_378 (Finsupp.single l (n : ℤ)) =
      ((n : ℝ≥0) : ℝ) • aux_sym_4249.AuxNs4096.aux_sym_378 (Finsupp.single l 1) := by
    funext x
    unfold aux_sym_4249.AuxNs4096.aux_sym_378
    simp [Finsupp.sum_single_index]
  rw [aux_eq_lem_10749, MemLp.toLp_congr _ ((X.aux_lem_16681 (Finsupp.single l 1)).mem.const_smul ((n : ℝ≥0) : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun aux_sym_8385 x),
    MemLp.toLp_const_smul _ (X.aux_lem_16681 (Finsupp.single l 1)).mem, ← smul_neg, X.C.eq_of_nnreal_lem_173, ← aux_eq_lem_10749,
    show X.aux_decl_439 (Finsupp.single l 1) = X.aux_sym_1545 l from rfl, X.aux_eq_lem_3632]

theorem of_nnreal_finset_lem_3 (s : Finset ℕ) (c : ℕ → ℝ≥0) (N : ℕ → aux_sym_10453 p m) (hN : ∀ l, AuxStruct11 (1 : aux_sym_2902 p m) (N l)) :
    Cone (X.ζ '' {N | AuxStruct11 (1 : aux_sym_2902 p m) N}) (aux_sym_4518 s fun l => c l • X.ζ (N l)) := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => exact Cone.zero
  | cons l L ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Cone.box (Cone.smul _ (Cone.gen ⟨N l, hN l, rfl⟩)) ih

theorem aux_lem_11632 (k : ℕ →₀ ℤ) : Cone (X.ζ '' {N | AuxStruct11 (1 : aux_sym_2902 p m) N}) (X.aux_decl_439 k).up := by
  induction k using Finsupp.induction with
  | zero =>
    rw [MeasurePrimeNs6.nnreal_eq_lem_11 X (k := 0) (fun l => le_refl _)]
    exact of_nnreal_finset_lem_3 X _ _ _ fun l => aux_lem_6608 l
  | single_add a b f _ _ ih =>
    rw [MeasurePrimeNs6.aux_eq_lem_8072]
    refine Cone.box ?_ ih
    rcases le_or_gt 0 b with hb | hb
    · rw [MeasurePrimeNs6.nnreal_eq_lem_11 X (k := Finsupp.single a b) fun l => by
        by_cases h : a = l <;> simp [Finsupp.single_apply, h, hb]]
      exact of_nnreal_finset_lem_3 X _ _ _ fun l => aux_lem_6608 l
    · have hs : Finsupp.single a b = -Finsupp.single a (((-b).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega), Finsupp.single_neg, neg_neg]
      rw [hs, X.aux_eq_lem_7508]
      show Cone _ (X.aux_decl_439 (Finsupp.single a (((-b).toNat : ℕ) : ℤ))).aux_sym_9054
      rw [nnreal_finsupp_eq_lem_2]
      exact Cone.smul _ (Cone.gen ⟨hyp 1 a, aux_lem_32819 a, rfl⟩)

def auxDef_12582 (k : ℕ →₀ ℤ) : Lp ℝ 2 X.C.ν := (X.aux_lem_16681 k).mem.toLp (aux_sym_4249.AuxNs4096.aux_sym_378 k)

theorem aux_sym_4866 (k k' : ℕ →₀ ℤ) : aux_sym_4249.AuxNs4096.aux_sym_378 (k + k') = aux_sym_4249.AuxNs4096.aux_sym_378 k + aux_sym_4249.AuxNs4096.aux_sym_378 k' := by
  funext x
  unfold aux_sym_4249.AuxNs4096.aux_sym_378
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ c₁ c₂ => by push_cast; ring)]
  rfl

theorem aux_eq_lem_9065 (k k' : ℕ →₀ ℤ) : auxDef_12582 X (k + k') = auxDef_12582 X k + auxDef_12582 X k' := by
  unfold auxDef_12582
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (aux_sym_4866 k k') x)

theorem finsupp_eq_lem_77 (a : ℕ) (b : ℤ) : auxDef_12582 X (Finsupp.single a b) = (b : ℝ) • auxDef_12582 X (Finsupp.single a 1) := by
  have aux_sym_8385 : aux_sym_4249.AuxNs4096.aux_sym_378 (Finsupp.single a b) = (b : ℝ) • aux_sym_4249.AuxNs4096.aux_sym_378 (Finsupp.single a 1) := by
    funext x
    unfold aux_sym_4249.AuxNs4096.aux_sym_378
    simp [Finsupp.sum_single_index]
  unfold auxDef_12582
  rw [MemLp.toLp_congr _ ((X.aux_lem_16681 (Finsupp.single a 1)).mem.const_smul (b : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun aux_sym_8385 x), MemLp.toLp_const_smul]

theorem aux_eq_lem_13473 {a l : ℕ} (aux_sym_8854 : a ≠ l) : aux_sym_251 (aux_sym_253 a : aux_sym_7019 p m) ⊓ aux_sym_251 (aux_sym_253 l) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨h1, h2⟩
  rw [Submodule.mem_bot]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h2
  have h := congrArg (fun v : aux_sym_7019 p m => v a) hd
  simp [Finsupp.single_apply, Ne.symm aux_sym_8854] at h
  simp [← h]

theorem aux_lt_lem_1114 (l : ℕ) : 0 < auxDef_5109 (aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m)) ⊥ := by
  rw [← aux_eq_lem_2083, aux_eq_lem_9765 (aux_lem_21015 (l := l) (by simp)) le_rfl]
  positivity

theorem finsupp_lem_3 (a l : ℕ) :
    inner ℝ (auxDef_12582 X (Finsupp.single a 1)) (auxDef_12582 X (Finsupp.single l 1)) =
      κ * auxDef_5109 (aux_sym_251 (aux_sym_253 a : aux_sym_7019 p m) ⊓ aux_sym_251 (aux_sym_253 l)) ⊥ := by
  rw [← X.C.aux_sym_8375]
  show aux_sym_6129 (X.aux_sym_1545 a).up (X.aux_sym_1545 l).up = _
  rw [X.aux_eq_lem_13061, X.aux_eq_lem_13061]
  exact X.aux_sym_8186.fld_1128 _ _ (Submodule.fg_span_singleton _) (Submodule.fg_span_singleton _)

theorem finsupp_eq_lem_126 (k : ℕ →₀ ℤ) (l : ℕ) :
    inner ℝ (auxDef_12582 X k) (auxDef_12582 X (Finsupp.single l 1)) = (k l : ℝ) * (κ * auxDef_5109 (aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m)) ⊥) := by
  induction k using Finsupp.induction with
  | zero =>
    have h0 : auxDef_12582 X 0 = 0 := by
      have h := aux_eq_lem_9065 X 0 0
      rw [add_zero] at h
      exact left_eq_add.1 h
    simp [h0]
  | single_add a b f _ _ ih =>
    rw [aux_eq_lem_9065, inner_add_left, finsupp_eq_lem_77, real_inner_smul_left, finsupp_lem_3, ih]
    by_cases aux_sym_8854 : a = l
    · subst aux_sym_8854
      simp only [inf_idem, Finsupp.add_apply, Finsupp.single_eq_same]
      push_cast
      ring
    · rw [aux_eq_lem_13473 aux_sym_8854, Finsupp.add_apply, Finsupp.single_apply, if_neg aux_sym_8854]
      have hr : auxDef_5109 (⊥ : aux_sym_10453 p m) ⊥ = 0 := by
        unfold auxDef_5109
        simp
      rw [hr]
      push_cast
      ring

theorem aux_eq_zero_lem_793 (hκ : 0 < κ) {k : ℕ →₀ ℤ} (hk : k ≠ 0) (a : ℝ) : (X.aux_decl_439 k).up.aux_decl_3 {a} = 0 := by
  have hN : AuxNs285 (X.aux_decl_439 k).up := X.aux_sym_8186.normal 1 _ (aux_lem_11632 X k)
  have aux_sym_8036 : (aux_sym_2804 (X.aux_decl_439 k).up ^ 2).toNNReal ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ : ∃ l, k l ≠ 0 := by
      by_contra aux_sym_3246
      push_neg at aux_sym_3246
      exact hk (Finsupp.ext aux_sym_3246)
    have h1 : aux_sym_2804 (X.aux_decl_439 k).up ^ 2 = 0 := le_antisymm (Real.toNNReal_eq_zero.1 h0) (sq_nonneg _)
    have hF : auxDef_12582 X k = 0 := by
      have h2 : inner ℝ (auxDef_12582 X k) (auxDef_12582 X k) = 0 := by
        rw [← X.C.aux_sym_8375]
        show aux_sym_6129 (X.aux_decl_439 k).up (X.aux_decl_439 k).up = 0
        rw [aux_sym_2604, h1]
      exact inner_self_eq_zero.1 h2
    have h3 := finsupp_eq_lem_126 X k l
    rw [hF, inner_zero_left] at h3
    have hr := aux_lt_lem_1114 (p := p) (m := m) l
    have aux_sym_8910 : (k l : ℝ) ≠ 0 := by exact_mod_cast hl
    exact mul_ne_zero aux_sym_8910 (by positivity) h3.symm
  rw [show (X.aux_decl_439 k).up.aux_decl_3 = _ from hN]
  exact ProbabilityTheory.gaussianReal_absolutelyContinuous 0 aux_sym_8036 Real.volume_singleton

end aux_sym_10207.AuxNs829.MeasureSubmoduleNs2
