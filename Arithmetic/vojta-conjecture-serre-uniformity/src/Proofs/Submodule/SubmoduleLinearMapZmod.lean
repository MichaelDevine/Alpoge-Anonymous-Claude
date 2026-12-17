module
public import Proofs.Measure.MeasureSubmoduleZmod
import Proofs.Submodule.SubmoduleLinearMapZmodEqZero

@[expose] public section
open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_1256
variable {p m : ℕ}

def low (p m d : ℕ) : aux_sym_10453 p m := Finsupp.supported _ _ (Set.Iio d)

def auxDef_11798 (a : aux_sym_7019 p m) : Prop := ∃ g : aux_sym_2902 p m, aux_sym_1256.aux_sym_53 g 0 = a

variable [Fact p.Prime] {A A' N N' C C' : aux_sym_10453 p m} {g g' : aux_sym_2902 p m} {d : ℕ} {j : Fin d → ℕ}

theorem aux_iff_lem_1587 : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem aux_iff_lem_159 : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => ?_⟩
  · refine ⟨s.sup (fun a => a.support.sup id) + 1, hs ▸ Submodule.span_le.2 fun a ha l hl => ?_⟩
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := fun a => a.support.sup id) ha))
  · have : Finite (low p m d) := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp (Set.Iio d)).symm.toEquiv
    exact aux_iff_lem_1587.2 (Finite.of_injective _ (Submodule.inclusion_injective le))

theorem AuxNs3202.aux_lem_11666 (h : AuxNs3202 N) : ¬ N.FG := fun fg => by
  obtain ⟨d, le⟩ := aux_iff_lem_159.1 fg
  obtain ⟨l, mem, aux_sym_7269⟩ := (Eventually.and h (eventually_ge_atTop d)).exists
  have : l ∈ (aux_sym_253 l : aux_sym_7019 p m).support := by simpa using SubmoduleLinearMapNs8.one_ne_zero'
  exact absurd (le mem this) (not_lt.2 aux_sym_7269)

theorem AuxNs3202.mono (h : AuxNs3202 N) (le : N ≤ N') : AuxNs3202 N' := Eventually.mono h fun _ hl => le hl
theorem AuxNs3202.aux_decl_208 (h : AuxNs3202 N) (h' : AuxNs3202 N') : AuxNs3202 (N ⊓ N') := h.and h'
theorem aux_lem_18115 : AuxNs3202 (⊤ : aux_sym_10453 p m) := .of_forall fun _ => trivial
theorem aux_lem_27310 (g : aux_sym_2902 p m) (d : ℕ) : AuxNs3202 (aux_sym_3399 g d) := by
  filter_upwards [g.2, eventually_ge_atTop d] with l fixed aux_sym_7269
  exact Submodule.subset_span ⟨l, aux_sym_7269, fixed⟩

theorem aux_lem_33376 (g : aux_sym_2902 p m) (l : ℕ) : AuxNs3202 (hyp g l) := by
  filter_upwards [g.2, eventually_ne_atTop l] with k fixed ne
  exact Submodule.subset_span ⟨k, ne, fixed⟩

theorem aux_lem_21026 (a : aux_sym_7019 p m) (i : ℕ) : (aux_decl_292 a i).FG := Submodule.fg_span_singleton _
theorem aux_lem_22331 (g : aux_sym_2902 p m) (j : Fin d → ℕ) : (aux_decl_431 g j).FG := Submodule.fg_iSup _ fun _ => aux_lem_21026 _ _
theorem aux_lem_15755 (d : ℕ) : (low p m d).FG := aux_iff_lem_159.2 ⟨d, le_rfl⟩
theorem aux_lem_31501 (h : N'.FG) (le : N ≤ N') : N.FG := by
  obtain ⟨d, le'⟩ := aux_iff_lem_159.1 h
  exact aux_iff_lem_159.2 ⟨d, le.trans le'⟩

theorem AuxNs3625.aux_decl_213 (h : AuxNs3625 N) (h' : AuxNs3625 N') : AuxNs3625 (N ⊔ N') := by
  rcases h with h | h
  · exact h'.imp h.sup fun h' => h'.mono le_sup_right
  · exact .inr (h.mono le_sup_left)

theorem AuxNs3625.aux_decl_208 (h : AuxNs3625 N) (h' : AuxNs3625 N') : AuxNs3625 (N ⊓ N') := by
  rcases h with h | h
  · exact .inl (aux_lem_31501 h inf_le_left)
  · exact h'.imp (fun h' => aux_lem_31501 h' inf_le_right) h.aux_decl_208

theorem AuxStruct11.aux_sym_2611 (h : AuxStruct11 g N) : AuxNs3625 N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact .inl (aux_lem_22331 g j)
  · exact .inr ((aux_lem_27310 g d).mono le_sup_right)

theorem AuxNs6004.aux_sym_2611 {l : ℕ} (h : AuxNs6004 g l N) : AuxNs3625 N := h.imp And.left And.left
private theorem aux_eq_lem_11951 (d : ℕ) : low p m d = aux_decl_431 1 fun _ : Fin d => m + 1 := by
  rw [SubmoduleLinearMapNs8.aux_eq_lem_12136, low, Finsupp.supported_eq_span_single]
  rfl

private theorem aux_lem_711 (g : aux_sym_2902 p m) (d : ℕ) : IsCompl (aux_decl_431 g fun _ : Fin d => m + 1) (aux_sym_3399 g d) := by
  simpa only [SubmoduleLinearMapNs8.aux_eq_lem_12136, aux_sym_3399, Set.compl_Iio] using SubmoduleLinearMapNs8.aux_lem_32678 g (Set.Iio d)

private theorem aux_lem_12833 (d : ℕ) : IsCompl (low p m d) (aux_sym_3399 1 d) := aux_eq_lem_11951 (p := p) (m := m) d ▸ aux_lem_711 1 d

theorem aux_eq_lem_689 (h : ∀ l, d ≤ l → aux_sym_253 l ∈ C) : C = C ⊓ low p m d ⊔ aux_sym_3399 1 d := by
  have le : aux_sym_3399 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  rw [inf_sup_assoc_of_le _ le, (aux_lem_12833 d).sup_eq_top, inf_top_eq]

theorem aux_lem_13876 (d : ℕ) : IsCompl (low p m d) (aux_sym_3399 1 d) :=
  aux_lem_12833 d

theorem aux_lem_18701 (g : aux_sym_2902 p m) (l : ℕ) : IsCompl (.span _ {aux_sym_1256.aux_sym_53 g l}) (hyp g l) := by
  simpa only [hyp, Set.image_singleton] using SubmoduleLinearMapNs8.aux_lem_32678 g {l}

theorem aux_lem_16588 (g : aux_sym_2902 p m) (d : ℕ) : IsCompl (aux_decl_431 g fun _ : Fin d => m + 1) (aux_sym_3399 g d) :=
  aux_lem_711 g d

theorem aux_sym_1759 (N : aux_sym_10453 p m) : aux_sym_192 1 N = N :=
  Submodule.map_id N

theorem aux_lem_29333 (g g' : aux_sym_2902 p m) (N : aux_sym_10453 p m) : aux_sym_192 (g * g') N = aux_sym_192 g (aux_sym_192 g' N) :=
  Submodule.map_comp _ _ N

theorem aux_eq_lem_7283 : aux_sym_192 g (N ⊔ N') = aux_sym_192 g N ⊔ aux_sym_192 g N' := Submodule.map_sup _ _ _
theorem aux_eq_lem_5771 : aux_sym_192 g (N ⊓ N') = aux_sym_192 g N ⊓ aux_sym_192 g N' := Submodule.map_inf _ g.1.injective
theorem aux_eq_lem_4169 : aux_sym_192 g (⊥ : aux_sym_10453 p m) = ⊥ := Submodule.map_bot _

theorem aux_eq_lem_332 (s : Set (aux_sym_7019 p m)) : aux_sym_192 g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ s

theorem aux_eq_lem_5195 (a : aux_sym_7019 p m) (i : ℕ) : aux_sym_192 g (aux_decl_292 a i) = aux_decl_292 (g.1 a) i := by
  rw [aux_decl_292, aux_eq_lem_332, Set.image_singleton, map_smul, aux_decl_292]

theorem aux_eq_lem_4494 : aux_sym_192 g (aux_decl_431 g' j) = aux_decl_431 (g * g') j := by
  rw [aux_decl_431, aux_sym_192, Submodule.map_iSup]
  exact iSup_congr fun l => aux_eq_lem_5195 _ _

theorem aux_eq_lem_875 (l : ℕ) : aux_sym_192 g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, aux_eq_lem_332, ← Set.image_comp]
  rfl

theorem aux_iff_lem_1092 : (aux_sym_192 g N).FG ↔ N.FG := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  rw [← aux_sym_1759 N, ← inv_mul_cancel g, aux_lem_29333]
  exact h.map _

theorem aux_iff_lem_1989 : AuxNs3202 (aux_sym_192 g N) ↔ AuxNs3202 N := by
  refine eventually_congr (Eventually.mono g.2 fun l fixed => ⟨?_, fun h => ⟨_, h, fixed⟩⟩)
  rintro ⟨a, ha, e⟩
  obtain rfl : a = aux_sym_253 l := g.1.injective (e.trans fixed.symm)
  exact ha

theorem AuxNs3625.aux_sym_192 (h : AuxNs3625 N) (g : aux_sym_2902 p m) : AuxNs3625 (aux_sym_192 g N) := h.imp aux_iff_lem_1092.2 aux_iff_lem_1989.2

theorem AuxNs6004.aux_sym_192 {l : ℕ} (h : AuxNs6004 g' l N) (g : aux_sym_2902 p m) : AuxNs6004 (g * g') l (aux_sym_192 g N) := by
  refine h.imp (fun h => ⟨aux_iff_lem_1092.2 h.1, ?_⟩) fun h => ⟨aux_iff_lem_1989.2 h.1, _, h.2, rfl⟩
  rw [← aux_eq_lem_875]
  exact Submodule.map_mono h.2

private theorem aux_le_lem_2237 (h : AuxNs4788.AuxStruct101 g d) : aux_sym_192 g (low p m d) ≤ low p m d := by
  conv_lhs => rw [low, Finsupp.supported_eq_span_single, aux_eq_lem_332]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩ k hk
  exact Finset.mem_range.1 (h.2 l hl hk)

theorem eventually_filter_eq_lem_36 (g : aux_sym_2902 p m) : ∀ᶠ d in atTop,
    aux_sym_192 g (low p m d) = low p m d ∧ aux_sym_3399 g d = aux_sym_3399 1 d ∧ (aux_decl_431 g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [AuxNs4788.eventually_filter_lem_39 g, AuxNs4788.eventually_filter_lem_39 g⁻¹] with d h h'
  have aux_sym_10934 : aux_sym_192 g (low p m d) = low p m d := by
    refine le_antisymm (aux_le_lem_2237 h) ?_
    conv_lhs => rw [← aux_sym_1759 (low p m d), ← mul_inv_cancel g, aux_lem_29333]
    exact Submodule.map_mono (aux_le_lem_2237 h')
  refine ⟨aux_sym_10934, congrArg (Submodule.span _) (Set.image_congr h.1), ?_⟩
  rw [← aux_sym_10934, aux_eq_lem_11951, aux_eq_lem_4494, mul_one]

theorem aux_eq_lem_2083 (a : aux_sym_7019 p m) : aux_decl_292 a (m + 1) = .span _ {a} := by simp [aux_decl_292]
theorem aux_eq_lem_4179 (a : aux_sym_7019 p m) : aux_decl_292 a 0 = ⊥ := by
  rw [aux_decl_292, SubmoduleLinearMapNs8.aux_eq_zero_lem_14 (Nat.sub_zero _).ge, zero_smul, Submodule.span_zero_singleton]

theorem aux_lem_19853 (a : aux_sym_7019 p m) {i i' : ℕ} (h : i ≤ i') : aux_decl_292 a i ≤ aux_decl_292 a i' := by
  obtain ⟨c, hc⟩ := pow_dvd_pow (p : ZMod (p ^ (m + 1))) (Nat.sub_le_sub_left h (m + 1))
  rw [aux_decl_292, Submodule.span_singleton_le_iff_mem, hc, mul_comm, mul_smul]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

private theorem aux_ne_zero_lem_865 (g : aux_sym_2902 p m) (l : ℕ) : zmodDef_53 (aux_sym_1256.aux_sym_53 g l) ≠ 0 := fun zero => by
  have aux_sym_2280 : (p : ZMod (p ^ (m + 1))) ^ m • aux_sym_1256.aux_sym_53 g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := SubmoduleLinearMapNs8.zmod_iff_lem_9.1 (DFunLike.congr_fun zero k)
    rw [Finsupp.smul_apply, hc, smul_eq_mul, ← mul_assoc, ← pow_succ, SubmoduleLinearMapNs8.aux_eq_zero_lem_14 le_rfl, zero_mul]
    rfl
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at aux_sym_2280
  exact SubmoduleLinearMapNs8.zmod_ne_zero_lem_10 le_rfl aux_sym_2280

theorem aux_iff_lem_491 {a : aux_sym_7019 p m} : auxDef_11798 a ↔ zmodDef_53 a ≠ 0 := by
  refine ⟨fun ⟨g, e⟩ => e ▸ aux_ne_zero_lem_865 g 0, fun h => ?_⟩
  obtain ⟨g, hg⟩ := aux_lem_30523 (fun _ : Fin 1 => a) (linearIndependent_unique_iff.2 h) Fin.valEmbedding
  exact ⟨g, hg 0⟩

theorem aux_lem_20529 (g : aux_sym_2902 p m) (l : ℕ) : auxDef_11798 (aux_sym_1256.aux_sym_53 g l) :=
  aux_iff_lem_491.2 (aux_ne_zero_lem_865 g l)

set_option linter.unusedVariables false in
theorem zmod_iff_lem_12 (hj : ∀ l, j l ≤ m + 1) {a : aux_sym_7019 p m} : a ∈ aux_decl_431 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧ ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [SubmoduleLinearMapNs8.aux_lt_lem_1280, SubmoduleLinearMapNs8.aux_lem_582]
  refine ⟨fun h => ⟨fun l => ?_, fun l hl => ?_⟩, fun h l => ?_⟩
  · simpa only [dite_eq_left l.2] using h l
  · simpa only [dite_eq_right (not_lt.2 hl), SubmoduleLinearMapNs8.zmod_iff_lem_14] using h l
  · by_cases hl : l < d
    · simpa only [dite_eq_left hl] using h.1 ⟨l, hl⟩
    · simpa only [dite_eq_right hl, SubmoduleLinearMapNs8.zmod_iff_lem_14] using h.2 l (not_lt.1 hl)

theorem zmod_iff_lem_4 (hj : ∀ l, j l ≤ m + 1) {a : aux_sym_7019 p m} {i : ℕ} (hi : i ≤ m + 1) : aux_decl_292 a i ≤ aux_decl_431 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [aux_decl_292, Submodule.span_singleton_le_iff_mem, zmod_iff_lem_12 hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · have := hj l
    rw [SubmoduleLinearMapNs8.zmod_iff_lem (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by omega]
  · rw [← SubmoduleLinearMapNs8.zmod_iff_lem_14, SubmoduleLinearMapNs8.zmod_iff_lem le_rfl, Nat.sub_sub_self hi]

theorem aux_lt_lem_518 {d' : ℕ} (h : d ≤ d') :
    aux_decl_431 g j = aux_decl_431 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [SubmoduleLinearMapNs8.aux_lt_lem_1280, SubmoduleLinearMapNs8.aux_lt_lem_1280]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · simp [hl]

theorem aux_lt_lem_415 {d' : ℕ} (h : d ≤ d') : aux_decl_431 g j ⊔ aux_sym_3399 g d =
    (aux_decl_431 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ aux_sym_3399 g d' := by
  rw [SubmoduleLinearMapNs8.aux_lt_lem_1280, SubmoduleLinearMapNs8.aux_lt_lem_1280, SubmoduleLinearMapNs8.aux_lt_lem_494, SubmoduleLinearMapNs8.aux_lt_lem_494, SubmoduleLinearMapNs8.aux_eq_lem_7282, SubmoduleLinearMapNs8.aux_eq_lem_7282]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · by_cases hl' : l < d' <;> simp [hl, hl']

theorem aux_eq_lem_9025 (hj : ∀ l, j l ≤ m + 1) :
    (aux_decl_431 g j ⊔ aux_sym_3399 g d) ⊓ (aux_decl_431 g fun _ : Fin d => m + 1) = aux_decl_431 g j := by
  have le : aux_decl_431 g j ≤ aux_decl_431 g fun _ : Fin d => m + 1 := iSup_mono fun l => aux_lem_19853 _ (hj l)
  rw [sup_inf_assoc_of_le _ le, (aux_lem_711 g d).symm.inf_eq_bot, sup_bot_eq]

private theorem aux_eq_lem_14161 (j : Fin (d + 1) → ℕ) :
    aux_decl_431 g j = (aux_decl_431 g fun l : Fin d => j l.castSucc) ⊔ aux_decl_292 (aux_sym_1256.aux_sym_53 g d) (j (Fin.last d)) := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (iSup_le fun l => ?_) ?_)
  · induction l using Fin.lastCases with
    | last => exact le_sup_right
    | cast l => exact le_sup_of_le_left (le_iSup (fun l : Fin d => aux_decl_292 (aux_sym_1256.aux_sym_53 g l) (j l.castSucc)) l)
  · exact le_iSup (fun l : Fin (d + 1) => aux_decl_292 (aux_sym_1256.aux_sym_53 g l) (j l)) l.castSucc
  · exact le_iSup (fun l : Fin (d + 1) => aux_decl_292 (aux_sym_1256.aux_sym_53 g l) (j l)) (Fin.last d)

private theorem aux_eq_lem_11490 (i i' : ℕ) : aux_decl_431 g ![i, i'] = aux_decl_292 (aux_sym_1256.aux_sym_53 g 0) i ⊔ aux_decl_292 (aux_sym_1256.aux_sym_53 g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  induction l using Fin.cases with
  | zero => exact le_sup_left
  | succ l => exact Subsingleton.elim 0 l ▸ le_sup_right

theorem aux_ne_zero_lem_1008 (g : aux_sym_2902 p m) (s) : ∃ g' : aux_sym_2902 p m, aux_sym_1256.aux_sym_53 g' 0 = aux_sym_1256.aux_sym_53 g 0 + s • aux_sym_1256.aux_sym_53 g 1 ∧
    (∀ l, l ≠ 0 → aux_sym_1256.aux_sym_53 g' l = aux_sym_1256.aux_sym_53 g l) ∧ submoduleZmodDef g s = aux_decl_431 g' ![m + 1, m] := by
  obtain ⟨t, zero, off⟩ := SubmoduleLinearMapNs8.aux_lem_16621 (p := p) (m := m) s
  have zero' : aux_sym_1256.aux_sym_53 (g * t) 0 = aux_sym_1256.aux_sym_53 g 0 + s • aux_sym_1256.aux_sym_53 g 1 := by
    rw [← map_smul, ← map_add, ← zero]
    rfl
  have h_step_31934 : ∀ l, l ≠ 0 → aux_sym_1256.aux_sym_53 (g * t) l = aux_sym_1256.aux_sym_53 g l := fun l hl => congrArg g.1 (off l hl)
  refine ⟨g * t, zero', h_step_31934, ?_⟩
  rw [aux_eq_lem_11490, aux_eq_lem_2083, zero', h_step_31934 1 one_ne_zero, aux_decl_292, Nat.add_sub_cancel_left, pow_one, submoduleZmodDef, Submodule.span_insert]

theorem aux_eq_lem_10597 (g : aux_sym_2902 p m) : (.span _ {aux_sym_1256.aux_sym_53 g 0, aux_sym_1256.aux_sym_53 g 1} : aux_sym_10453 p m) = aux_decl_431 g ![m + 1, m + 1] := by
  rw [aux_eq_lem_11490, aux_eq_lem_2083, aux_eq_lem_2083, Submodule.span_insert]

theorem aux_ne_zero_lem_27 (h : A.FG ∨ AuxNs3202 N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have fin : ∀ A : aux_sym_10453 p m, A.FG → N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := fun A hA =>
    have : Finite A.toAddSubgroup := aux_iff_lem_1587.1 hA
    AddSubgroup.index_ne_zero_of_finite
  rcases h with h | h
  · exact fin A h
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    have le : aux_sym_3399 1 d ≤ N := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hd l hl)
    have top : low p m d ⊔ N = ⊤ := top_unique ((aux_lem_12833 d).sup_eq_top.ge.trans (sup_le_sup_left le _))
    refine fun zero => fin _ (aux_lem_15755 d) ?_
    rw [← AddSubgroup.relIndex_sup_right, ← Submodule.sup_toAddSubgroup, top]
    exact AddSubgroup.relIndex_eq_zero_of_le_right le_top zero

theorem aux_eq_zero_lem_972 (h : A ≤ N) : auxDef_5109 A N = 0 := by
  rw [auxDef_5109, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem aux_eq_lem_14021 (A N : aux_sym_10453 p m) : auxDef_5109 A (A ⊓ N) = auxDef_5109 A N := by
  rw [auxDef_5109, auxDef_5109, ← AddSubgroup.inf_relIndex_left A.toAddSubgroup N.toAddSubgroup]
  rfl

theorem aux_eq_lem_14629 (A N : aux_sym_10453 p m) : auxDef_5109 (A ⊔ N) N = auxDef_5109 A N := by
  rw [auxDef_5109, auxDef_5109, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right]

theorem aux_eq_lem_1478 {N'' : aux_sym_10453 p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ AuxNs3202 N'') :
    auxDef_5109 N N'' = auxDef_5109 N N' + auxDef_5109 N' N'' := by
  have mul := AddSubgroup.relIndex_mul_relIndex N''.toAddSubgroup N'.toAddSubgroup N.toAddSubgroup h₁ h₂
  have ne := aux_ne_zero_lem_27 h
  rw [← mul, mul_ne_zero_iff] at ne
  rw [auxDef_5109, ← mul, Nat.cast_mul, Real.logb_mul (Nat.cast_ne_zero.2 ne.1) (Nat.cast_ne_zero.2 ne.2), add_comm]
  rfl

theorem aux_eq_lem_2468 (h : N.FG) (h' : N'.FG) : auxDef_5109 (N ⊔ N') ⊥ + auxDef_5109 (N ⊓ N') ⊥ = auxDef_5109 N ⊥ + auxDef_5109 N' ⊥ := by
  rw [aux_eq_lem_1478 bot_le le_sup_right (.inl (h.sup h')), aux_eq_lem_1478 (N := N) bot_le inf_le_left (.inl h), aux_eq_lem_14629,
    aux_eq_lem_14021]
  ring

private theorem aux_eq_lem_9409 (g : aux_sym_2902 p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) : auxDef_5109 (aux_decl_292 (aux_sym_1256.aux_sym_53 g l) i) ⊥ = i := by
  have aux_sym_3251 : ∀ x : aux_sym_7019 p m, (Submodule.span (ZMod (p ^ (m + 1))) {x}).toAddSubgroup = .zmultiples x := fun x => by
    refine le_antisymm (fun y hy => ?_) (AddSubgroup.zmultiples_le_of_mem (Submodule.mem_span_singleton_self x))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_mem_zmultiples x k
  have inj : Function.Injective (LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) _ (aux_sym_1256.aux_sym_53 g l)) := fun c c' e => by
    have : g.1 (c • aux_sym_253 l) = g.1 (c' • aux_sym_253 l) := by simpa only [map_smul, LinearMap.toSpanSingleton_apply] using e
    simpa using DFunLike.congr_fun (g.1.injective this) l
  have order := addOrderOf_injective (LinearMap.toSpanSingleton _ _ (aux_sym_1256.aux_sym_53 g l)).toAddMonoidHom inj
    ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))
  rw [SubmoduleLinearMapNs8.zmod_eq_lem_99 hi] at order
  have one_lt : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [auxDef_5109, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left, aux_decl_292, aux_sym_3251, Nat.card_zmultiples]
  erw [order]
  rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one one_lt, mul_one]

theorem sum_eq_lem_775 (hj : ∀ l, j l ≤ m + 1) : auxDef_5109 (aux_decl_431 g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [aux_eq_zero_lem_972 (A := aux_decl_431 g j) (iSup_le fun l : Fin 0 => l.elim0), Finset.univ_eq_empty, Finset.sum_empty]
  | succ d ih =>
    have low : (aux_decl_431 g fun l : Fin d => j l.castSucc) ≤ aux_decl_431 g fun _ : Fin d => m + 1 :=
      iSup_mono fun l => aux_lem_19853 _ (hj _)
    have high : aux_decl_292 (aux_sym_1256.aux_sym_53 g d) (j (Fin.last d)) ≤ aux_sym_3399 g d :=
      ((aux_lem_19853 _ (hj _)).trans (aux_eq_lem_2083 _).le).trans (Submodule.span_mono (by simpa using ⟨d, le_rfl, rfl⟩))
    have aux_sym_4634 := aux_eq_lem_2468 (aux_lem_22331 g fun l : Fin d => j l.castSucc) (aux_lem_21026 (aux_sym_1256.aux_sym_53 g d) (j (Fin.last d)))
    rw [((aux_lem_711 g d).disjoint.mono low high).eq_bot, aux_eq_zero_lem_972 le_rfl, add_zero, ← aux_eq_lem_14161,
      ih fun l => hj _, aux_eq_lem_9409 g d (hj _)] at aux_sym_4634
    rw [aux_sym_4634, Fin.sum_univ_castSucc]

theorem aux_eq_lem_9765 {a : aux_sym_7019 p m} (ha : auxDef_11798 a) {i : ℕ} (hi : i ≤ m + 1) : auxDef_5109 (aux_decl_292 a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact aux_eq_lem_9409 g 0 hi

theorem aux_eq_lem_11504 (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    auxDef_5109 N A' = auxDef_5109 (N ⊓ A) ⊥ ∧ auxDef_5109 ⊤ (N ⊔ A') = auxDef_5109 A N := by
  constructor
  · have aux_sym_9193 : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
    rw [← aux_eq_lem_14021 N A']
    conv_lhs => enter [1]; rw [hN]
    rw [aux_eq_lem_14629, ← aux_eq_lem_14021, aux_sym_9193]
  · have top : A ⊔ (N ⊔ A') = ⊤ := top_unique (h.sup_eq_top.ge.trans (sup_le_sup_left le_sup_right _))
    have part : N ⊔ A' = N ⊓ A ⊔ A' := by
      conv_lhs => rw [hN]
      rw [sup_assoc, sup_eq_right.2 (inf_le_right : N ⊓ A' ≤ A')]
    have meet : A ⊓ (N ⊔ A') = A ⊓ N := by
      rw [part, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
    rw [← top, aux_eq_lem_14629, ← aux_eq_lem_14021, meet, aux_eq_lem_14021]

end aux_sym_4249.AuxNs4096
