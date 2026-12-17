module
public import Proofs.Measure.MeasureSubmoduleZmod
import Proofs.Submodule.SubmoduleLinearMapZmod18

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

private theorem aux_eq_lem_10253 (d : ℕ) : low p m d = .span _ (aux_sym_253 '' Set.Iio d) :=
  Finsupp.supported_eq_span_single (ZMod (p ^ (m + 1))) (Set.Iio d)

private theorem aux_eq_lem_11951 (d : ℕ) : low p m d = aux_decl_431 1 fun _ : Fin d => m + 1 := by
  rw [SubmoduleLinearMapNs8.aux_eq_lem_12136, aux_eq_lem_10253]
  rfl

theorem aux_lem_15755 (d : ℕ) : (low p m d).FG := by
  rw [aux_eq_lem_10253]
  exact Submodule.fg_span ((Set.finite_Iio d).image _)

theorem aux_lem_31501 (h : N'.FG) (le : N ≤ N') : N.FG := h.of_le le

theorem aux_iff_lem_1587 : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem aux_iff_lem_159 : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => aux_lem_31501 (aux_lem_15755 d) le⟩
  refine ⟨(s.biUnion fun a => a.support).sup id + 1, hs ▸ Submodule.span_le.2 fun a ha => ?_⟩
  refine (Finsupp.mem_supported _ _).2 fun l hl => Set.mem_Iio.2 (Nat.lt_succ_of_le ?_)
  exact Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨a, ha, hl⟩)

theorem AuxNs3202.aux_lem_11666 (h : AuxNs3202 N) : ¬ N.FG := fun hN => by
  obtain ⟨d, le⟩ := aux_iff_lem_159.1 hN
  obtain ⟨l, hl, hd⟩ := (h.and (eventually_ge_atTop d)).exists
  have := (Finsupp.mem_supported _ _).1 (le hl)
    (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 (show (aux_sym_253 l : aux_sym_7019 p m) l ≠ 0 by
      simpa using SubmoduleLinearMapNs8.one_ne_zero' (p := p) (m := m))))
  exact absurd this (by simpa using hd)

theorem AuxNs3202.mono (h : AuxNs3202 N) (le : N ≤ N') : AuxNs3202 N' := Eventually.mono h fun _ hl => le hl

theorem AuxNs3202.aux_decl_208 (h : AuxNs3202 N) (h' : AuxNs3202 N') : AuxNs3202 (N ⊓ N') := (h.and h').mono fun _ hl => hl

theorem aux_lem_18115 : AuxNs3202 (⊤ : aux_sym_10453 p m) := Eventually.of_forall fun _ => Submodule.mem_top

private theorem eventually_filter_eq_lem_22 (g : aux_sym_2902 p m) : ∀ᶠ l in atTop, aux_sym_1256.aux_sym_53 g l = aux_sym_253 l := g.2

theorem aux_lem_27310 (g : aux_sym_2902 p m) (d : ℕ) : AuxNs3202 (aux_sym_3399 g d) := by
  filter_upwards [eventually_filter_eq_lem_22 g, eventually_ge_atTop d] with l h hl
  exact h ▸ Submodule.subset_span ⟨l, hl, rfl⟩

theorem aux_lem_33376 (g : aux_sym_2902 p m) (l : ℕ) : AuxNs3202 (hyp g l) := by
  filter_upwards [eventually_filter_eq_lem_22 g, eventually_ne_atTop l] with k h hk
  exact h ▸ Submodule.subset_span ⟨k, hk, rfl⟩

theorem aux_lem_21026 (a : aux_sym_7019 p m) (i : ℕ) : (aux_decl_292 a i).FG := Submodule.fg_span_singleton _

theorem aux_lem_22331 (g : aux_sym_2902 p m) (j : Fin d → ℕ) : (aux_decl_431 g j).FG :=
  Submodule.fg_iSup _ fun _ => aux_lem_21026 _ _

theorem AuxNs3625.aux_decl_213 (h : AuxNs3625 N) (h' : AuxNs3625 N') : AuxNs3625 (N ⊔ N') := by
  rcases h with h | h
  · rcases h' with h' | h'
    · exact Or.inl (h.sup h')
    · exact Or.inr (h'.mono le_sup_right)
  · exact Or.inr (h.mono le_sup_left)

theorem AuxNs3625.aux_decl_208 (h : AuxNs3625 N) (h' : AuxNs3625 N') : AuxNs3625 (N ⊓ N') := by
  rcases h with h | h
  · exact Or.inl (aux_lem_31501 h inf_le_left)
  · rcases h' with h' | h'
    · exact Or.inl (aux_lem_31501 h' inf_le_right)
    · exact Or.inr (h.aux_decl_208 h')

theorem AuxStruct11.aux_sym_2611 (h : AuxStruct11 g N) : AuxNs3625 N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact Or.inl (aux_lem_22331 g j)
  · exact Or.inr ((aux_lem_27310 g d).mono le_sup_right)

theorem AuxNs6004.aux_sym_2611 {l : ℕ} (h : AuxNs6004 g l N) : AuxNs3625 N := h.imp And.left And.left

theorem aux_lem_16588 (g : aux_sym_2902 p m) (d : ℕ) :
    IsCompl (aux_decl_431 g fun _ : Fin d => m + 1) (aux_sym_3399 g d) := by
  rw [SubmoduleLinearMapNs8.aux_eq_lem_12136, aux_sym_3399, ← Set.compl_Iio]
  exact SubmoduleLinearMapNs8.aux_lem_32678 g _

theorem aux_lem_13876 (d : ℕ) : IsCompl (low p m d) (aux_sym_3399 1 d) := by
  rw [aux_eq_lem_11951]
  exact aux_lem_16588 1 d

theorem aux_eq_lem_689 (h : ∀ l, d ≤ l → aux_sym_253 l ∈ C) : C = C ⊓ low p m d ⊔ aux_sym_3399 1 d := by
  have le : aux_sym_3399 1 d ≤ C := Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl
  rw [inf_sup_assoc_of_le _ le, (aux_lem_13876 d).sup_eq_top, inf_top_eq]

theorem aux_lem_18701 (g : aux_sym_2902 p m) (l : ℕ) :
    IsCompl (.span _ {aux_sym_1256.aux_sym_53 g l}) (hyp g l) := by
  simpa [Set.image_singleton, hyp] using SubmoduleLinearMapNs8.aux_lem_32678 g {l}

theorem aux_sym_1759 (N : aux_sym_10453 p m) : aux_sym_192 1 N = N := Submodule.map_id N

theorem aux_lem_29333 (g g' : aux_sym_2902 p m) (N : aux_sym_10453 p m) : aux_sym_192 (g * g') N = aux_sym_192 g (aux_sym_192 g' N) :=
  Submodule.map_comp _ _ N

theorem aux_eq_lem_7283 : aux_sym_192 g (N ⊔ N') = aux_sym_192 g N ⊔ aux_sym_192 g N' := Submodule.map_sup _ _ _

theorem aux_eq_lem_5771 : aux_sym_192 g (N ⊓ N') = aux_sym_192 g N ⊓ aux_sym_192 g N' := Submodule.map_inf _ g.1.injective

theorem aux_eq_lem_4169 : aux_sym_192 g (⊥ : aux_sym_10453 p m) = ⊥ := Submodule.map_bot _

theorem aux_eq_lem_332 (s : Set (aux_sym_7019 p m)) : aux_sym_192 g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ _

theorem aux_eq_lem_5195 (a : aux_sym_7019 p m) (i : ℕ) : aux_sym_192 g (aux_decl_292 a i) = aux_decl_292 (g.1 a) i := by
  rw [aux_decl_292, aux_eq_lem_332, Set.image_singleton, aux_decl_292, map_smul]

theorem aux_eq_lem_4494 : aux_sym_192 g (aux_decl_431 g' j) = aux_decl_431 (g * g') j := by
  rw [aux_sym_192, aux_decl_431, Submodule.map_iSup]
  exact iSup_congr fun l => aux_eq_lem_5195 _ _

theorem aux_eq_lem_875 (l : ℕ) : aux_sym_192 g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, aux_eq_lem_332, Set.image_image]
  rfl

private theorem aux_lem_25809 (N : aux_sym_10453 p m) : aux_sym_192 g⁻¹ (aux_sym_192 g N) = N := by
  rw [← aux_lem_29333, inv_mul_cancel, aux_sym_1759]

theorem aux_iff_lem_1092 : (aux_sym_192 g N).FG ↔ N.FG :=
  ⟨fun h => aux_lem_25809 (g := g) N ▸ h.map _, fun h => h.map _⟩

theorem aux_iff_lem_1989 : AuxNs3202 (aux_sym_192 g N) ↔ AuxNs3202 N := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h, eventually_filter_eq_lem_22 g] with l hl hg
    have := (Submodule.mem_map_equiv _).1 hl
    rwa [g.1.symm_apply_eq.2 hg.symm] at this
  · filter_upwards [h, eventually_filter_eq_lem_22 g] with l hl hg
    exact hg ▸ Submodule.mem_map_of_mem hl

theorem AuxNs3625.aux_sym_192 (h : AuxNs3625 N) (g : aux_sym_2902 p m) : AuxNs3625 (aux_sym_192 g N) := h.imp aux_iff_lem_1092.2 aux_iff_lem_1989.2

theorem AuxNs6004.aux_sym_192 {l : ℕ} (h : AuxNs6004 g' l N) (g : aux_sym_2902 p m) : AuxNs6004 (g * g') l (aux_sym_192 g N) := by
  rcases h with ⟨hf, le⟩ | ⟨hc, mem⟩
  · exact Or.inl ⟨aux_iff_lem_1092.2 hf, aux_eq_lem_875 (g := g) l ▸ Submodule.map_mono le⟩
  · exact Or.inr ⟨aux_iff_lem_1989.2 hc, Submodule.mem_map_of_mem mem⟩

private theorem aux_le_lem_2237 (h : AuxNs4788.AuxStruct101 g d) : aux_sym_192 g (low p m d) ≤ low p m d := by
  rw [aux_eq_lem_10253, aux_eq_lem_332, Submodule.span_le, Set.image_image, ← aux_eq_lem_10253]
  rintro _ ⟨l, hl, rfl⟩
  exact (Finsupp.mem_supported (ZMod (p ^ (m + 1))) _).2 fun k hk =>
    Set.mem_Iio.2 (Finset.mem_range.1 (h.2 l hl (by simpa using hk)))

theorem eventually_filter_eq_lem_36 (g : aux_sym_2902 p m) : ∀ᶠ d in atTop,
    aux_sym_192 g (low p m d) = low p m d ∧ aux_sym_3399 g d = aux_sym_3399 1 d ∧
      (aux_decl_431 g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [AuxNs4788.eventually_filter_lem_39 g, AuxNs4788.eventually_filter_lem_39 g⁻¹] with d h h'
  have keep : aux_sym_192 g (low p m d) = low p m d := le_antisymm (aux_le_lem_2237 h) <| calc
    low p m d = aux_sym_192 g (aux_sym_192 g⁻¹ (low p m d)) := by rw [← aux_lem_29333, mul_inv_cancel, aux_sym_1759]
    _ ≤ aux_sym_192 g (low p m d) := Submodule.map_mono (aux_le_lem_2237 h')
  refine ⟨keep, ?_, ?_⟩
  · rw [aux_sym_3399, aux_sym_3399]
    refine congrArg _ (Set.image_congr fun l hl => ?_)
    exact (h.1 l hl).trans rfl
  · rw [SubmoduleLinearMapNs8.aux_eq_lem_12136, ← keep, aux_eq_lem_10253, aux_eq_lem_332, Set.image_image]

theorem aux_eq_lem_2083 (a : aux_sym_7019 p m) : aux_decl_292 a (m + 1) = .span _ {a} := by simp [aux_decl_292]

theorem aux_eq_lem_4179 (a : aux_sym_7019 p m) : aux_decl_292 a 0 = ⊥ := by
  rw [aux_decl_292, Nat.sub_zero, SubmoduleLinearMapNs8.aux_eq_zero_lem_14 le_rfl, zero_smul, Submodule.span_singleton_eq_bot.2 rfl]

theorem aux_lem_19853 (a : aux_sym_7019 p m) {i i' : ℕ} (h : i ≤ i') : aux_decl_292 a i ≤ aux_decl_292 a i' := by
  rw [aux_decl_292, aux_decl_292, Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  exact ⟨(p : ZMod (p ^ (m + 1))) ^ (m + 1 - i - (m + 1 - i')), by
    rw [smul_smul, ← pow_add, Nat.sub_add_cancel (by omega)]⟩

private theorem aux_ne_zero_lem_865 (g : aux_sym_2902 p m) (l : ℕ) : zmodDef_53 (aux_sym_1256.aux_sym_53 g l) ≠ 0 := fun h => by
  have hz : (p : ZMod (p ^ (m + 1))) ^ m • aux_sym_1256.aux_sym_53 g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := SubmoduleLinearMapNs8.zmod_iff_lem_9.1 (by simpa [zmodDef_53] using congrArg (· k) h)
    rw [Finsupp.smul_apply, smul_eq_mul, hc, ← mul_assoc, ← pow_succ, SubmoduleLinearMapNs8.aux_eq_zero_lem_14 le_rfl,
      zero_mul, Finsupp.zero_apply]
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at hz
  exact SubmoduleLinearMapNs8.zmod_ne_zero_lem_10 le_rfl hz

theorem aux_iff_lem_491 {a : aux_sym_7019 p m} : auxDef_11798 a ↔ zmodDef_53 a ≠ 0 :=
  ⟨fun ⟨g, e⟩ => e ▸ aux_ne_zero_lem_865 g 0, fun ha => (aux_lem_30523 ![a]
    (linearIndependent_unique_iff.2 (by simpa using ha)) Fin.valEmbedding).imp fun _ h => h 0⟩

theorem aux_lem_20529 (g : aux_sym_2902 p m) (l : ℕ) : auxDef_11798 (aux_sym_1256.aux_sym_53 g l) := aux_iff_lem_491.2 (aux_ne_zero_lem_865 g l)

set_option linter.unusedVariables false in
theorem zmod_iff_lem_12 (hj : ∀ l, j l ≤ m + 1) {a : aux_sym_7019 p m} : a ∈ aux_decl_431 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [SubmoduleLinearMapNs8.aux_lt_lem_1280, SubmoduleLinearMapNs8.aux_lem_582]
  refine ⟨fun h => ⟨fun l => by simpa [l.2] using h l, fun l hl => ?_⟩, fun ⟨h, h'⟩ l => ?_⟩
  · exact SubmoduleLinearMapNs8.zmod_iff_lem_14.1 (by simpa [not_lt.2 hl] using h l)
  · by_cases hl : l < d
    · simpa [hl] using h ⟨l, hl⟩
    · simp [hl, h' l (not_lt.1 hl)]

theorem zmod_iff_lem_4 (hj : ∀ l, j l ≤ m + 1) {a : aux_sym_7019 p m} {i : ℕ} (hi : i ≤ m + 1) :
    aux_decl_292 a i ≤ aux_decl_431 g j ↔
      (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
        ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [aux_decl_292, Submodule.span_singleton_le_iff_mem, zmod_iff_lem_12 hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · rw [SubmoduleLinearMapNs8.zmod_iff_lem (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by
      have := hj l; omega]
  · rw [← SubmoduleLinearMapNs8.zmod_iff_lem_14, SubmoduleLinearMapNs8.zmod_iff_lem le_rfl, show m + 1 - (m + 1 - i) = i by omega]

theorem aux_lt_lem_518 {d' : ℕ} (h : d ≤ d') :
    aux_decl_431 g j = aux_decl_431 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [SubmoduleLinearMapNs8.aux_lt_lem_1280, SubmoduleLinearMapNs8.aux_lt_lem_1280]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d
  · simp [h1, show l < d' by omega]
  · by_cases h2 : l < d' <;> simp [h1, h2]

theorem aux_lt_lem_415 {d' : ℕ} (h : d ≤ d') : aux_decl_431 g j ⊔ aux_sym_3399 g d =
    (aux_decl_431 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ aux_sym_3399 g d' := by
  rw [SubmoduleLinearMapNs8.aux_lt_lem_1280, SubmoduleLinearMapNs8.aux_lt_lem_1280, SubmoduleLinearMapNs8.aux_lt_lem_494, SubmoduleLinearMapNs8.aux_lt_lem_494,
    SubmoduleLinearMapNs8.aux_eq_lem_7282, SubmoduleLinearMapNs8.aux_eq_lem_7282]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d
  · simp [h1, show l < d' by omega]
  · by_cases h2 : l < d' <;> simp [h1, h2]

set_option linter.unusedVariables false in
theorem aux_eq_lem_9025 (hj : ∀ l, j l ≤ m + 1) :
    (aux_decl_431 g j ⊔ aux_sym_3399 g d) ⊓ (aux_decl_431 g fun _ : Fin d => m + 1) = aux_decl_431 g j := by
  rw [SubmoduleLinearMapNs8.aux_lt_lem_1280, SubmoduleLinearMapNs8.aux_lt_lem_1280, SubmoduleLinearMapNs8.aux_lt_lem_494, SubmoduleLinearMapNs8.aux_eq_lem_7282, SubmoduleLinearMapNs8.aux_eq_lem_3784]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d <;> simp [h1]

private theorem aux_eq_lem_11490 (i i' : ℕ) :
    aux_decl_431 g ![i, i'] = aux_decl_292 (aux_sym_1256.aux_sym_53 g 0) i ⊔ aux_decl_292 (aux_sym_1256.aux_sym_53 g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_)
    (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  fin_cases l
  · exact le_sup_left
  · exact le_sup_right

theorem aux_ne_zero_lem_1008 (g : aux_sym_2902 p m) (s) : ∃ g' : aux_sym_2902 p m,
    aux_sym_1256.aux_sym_53 g' 0 = aux_sym_1256.aux_sym_53 g 0 + s • aux_sym_1256.aux_sym_53 g 1 ∧
      (∀ l, l ≠ 0 → aux_sym_1256.aux_sym_53 g' l = aux_sym_1256.aux_sym_53 g l) ∧ submoduleZmodDef g s = aux_decl_431 g' ![m + 1, m] := by
  obtain ⟨t, h0, ht⟩ := SubmoduleLinearMapNs8.aux_lem_16621 (p := p) (m := m) s
  have e0 : aux_sym_1256.aux_sym_53 (g * t) 0 = aux_sym_1256.aux_sym_53 g 0 + s • aux_sym_1256.aux_sym_53 g 1 := by
    change g.1 (aux_sym_1256.aux_sym_53 t 0) = _
    rw [h0, map_add, map_smul]
  refine ⟨g * t, e0, fun l hl => congrArg g.1 (ht l hl), ?_⟩
  rw [aux_eq_lem_11490, aux_eq_lem_2083, aux_decl_292, e0,
    show aux_sym_1256.aux_sym_53 (g * t) 1 = _ from congrArg g.1 (ht 1 one_ne_zero),
    submoduleZmodDef, Submodule.span_insert,
    show m + 1 - m = 1 by omega, pow_one]

theorem aux_eq_lem_10597 (g : aux_sym_2902 p m) :
    (.span _ {aux_sym_1256.aux_sym_53 g 0, aux_sym_1256.aux_sym_53 g 1} : aux_sym_10453 p m) = aux_decl_431 g ![m + 1, m + 1] := by
  rw [aux_eq_lem_11490, aux_eq_lem_2083, aux_eq_lem_2083, Submodule.span_insert]

private theorem aux_eq_lem_13877 (A N : aux_sym_10453 p m) :
    (A ⊓ N).toAddSubgroup = A.toAddSubgroup ⊓ N.toAddSubgroup := rfl

private theorem aux_ne_zero_lem_471 (h : A.FG) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have : Finite A.toAddSubgroup := aux_iff_lem_1587.1 h
  exact AddSubgroup.index_ne_zero_of_finite (H := N.toAddSubgroup.addSubgroupOf A.toAddSubgroup)

theorem aux_ne_zero_lem_27 (h : A.FG ∨ AuxNs3202 N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  rcases h with h | h
  · exact aux_ne_zero_lem_471 h
  obtain ⟨d, hd⟩ := eventually_atTop.1 h
  have le : aux_sym_3399 (1 : aux_sym_2902 p m) d ≤ N := Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ hd l hl
  have top : ⊤ ≤ N ⊔ low p m d := by
    rw [← (aux_lem_13876 d).sup_eq_top, sup_comm N]
    exact sup_le_sup_left le _
  have : N.toAddSubgroup.IsFiniteRelIndex (N ⊔ low p m d).toAddSubgroup := ⟨by
    rw [Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_left]
    exact aux_ne_zero_lem_471 (aux_lem_15755 d)⟩
  exact (AddSubgroup.isFiniteRelIndex_of_le_right _ (K := A.toAddSubgroup)
    (L := (N ⊔ low p m d).toAddSubgroup) (le_top.trans top)).relIndex_ne_zero

theorem aux_eq_zero_lem_972 (h : A ≤ N) : auxDef_5109 A N = 0 := by
  rw [auxDef_5109, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem aux_eq_lem_14021 (A N : aux_sym_10453 p m) : auxDef_5109 A (A ⊓ N) = auxDef_5109 A N := by
  rw [auxDef_5109, auxDef_5109, aux_eq_lem_13877, AddSubgroup.inf_relIndex_left]

theorem aux_eq_lem_14629 (A N : aux_sym_10453 p m) : auxDef_5109 (A ⊔ N) N = auxDef_5109 A N := by
  rw [auxDef_5109, auxDef_5109, Submodule.sup_toAddSubgroup, sup_comm, AddSubgroup.relIndex_sup_left]

private theorem aux_lem_4997 {n : ℕ} (h : n ≠ 0) : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h

theorem aux_eq_lem_1478 {N'' : aux_sym_10453 p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ AuxNs3202 N'') :
    auxDef_5109 N N'' = auxDef_5109 N N' + auxDef_5109 N' N'' := by
  have a := aux_ne_zero_lem_27 (A := N') (N := N'') (h.imp (aux_lem_31501 · h₂) id)
  have b := aux_ne_zero_lem_27 (A := N) (N := N') (h.imp id (·.mono h₁))
  have e := AddSubgroup.relIndex_mul_relIndex (H := N''.toAddSubgroup) (K := N'.toAddSubgroup)
    (L := N.toAddSubgroup) h₁ h₂
  rw [auxDef_5109, auxDef_5109, auxDef_5109, ← e, Nat.cast_mul,
    Real.logb_mul (aux_lem_4997 a) (aux_lem_4997 b), add_comm]

private theorem card_eq_lem_7 (A : aux_sym_10453 p m) : auxDef_5109 A ⊥ = Real.logb p (Nat.card A) := by
  rw [auxDef_5109, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left]
  rfl

theorem aux_eq_lem_2468 (h : N.FG) (h' : N'.FG) :
    auxDef_5109 (N ⊔ N') ⊥ + auxDef_5109 (N ⊓ N') ⊥ = auxDef_5109 N ⊥ + auxDef_5109 N' ⊥ := by
  rw [aux_eq_lem_1478 (N := N ⊔ N') bot_le le_sup_left (Or.inl (h.sup h')),
    aux_eq_lem_1478 (N := N') (N' := N ⊓ N') bot_le inf_le_right (Or.inl h'), sup_comm N N', aux_eq_lem_14629,
    inf_comm N N', aux_eq_lem_14021]
  ring

private theorem aux_eq_lem_9409 (g : aux_sym_2902 p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) :
    auxDef_5109 (aux_decl_292 (aux_sym_1256.aux_sym_53 g l) i) ⊥ = i := by
  have e : (aux_decl_292 (aux_sym_1256.aux_sym_53 g l) i).toAddSubgroup =
      AddSubgroup.zmultiples ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • aux_sym_1256.aux_sym_53 g l) := by
    refine le_antisymm (fun y hy => ?_)
      (AddSubgroup.zmultiples_le.2 (Submodule.mem_span_singleton_self _))
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨r.val, ?_⟩
    change ((r.val : ℕ) : ℤ) • _ = r • _
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ZMod.natCast_zmod_val]
  have o : addOrderOf ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • aux_sym_1256.aux_sym_53 g l) = p ^ i := by
    rw [← SubmoduleLinearMapNs8.zmod_eq_lem_99 (p := p) hi]
    have ex : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • aux_sym_1256.aux_sym_53 g l =
        g.1.toLinearMap.toAddMonoidHom
          (Finsupp.singleAddHom l ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))) := by
      change _ = g.1 (Finsupp.single l _)
      rw [← Finsupp.smul_single_one, map_smul]
    rw [ex, addOrderOf_injective _ g.1.injective,
      addOrderOf_injective _ (Finsupp.single_injective l)]
  rw [card_eq_lem_7]
  change Real.logb p (Nat.card (aux_decl_292 _ i).toAddSubgroup) = _
  rw [e, Nat.card_zmultiples, o, Nat.cast_pow,
    Real.logb_pow, Real.logb_self_eq_one (by exact_mod_cast (Fact.out : p.Prime).one_lt), mul_one]

theorem sum_eq_lem_775 (hj : ∀ l, j l ≤ m + 1) : auxDef_5109 (aux_decl_431 g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [show aux_decl_431 g j = ⊥ from iSup_of_empty _, aux_eq_zero_lem_972 le_rfl]; simp
  | succ d ih =>
    set A := aux_decl_431 g fun l : Fin d => j l.castSucc
    set B := aux_decl_292 (aux_sym_1256.aux_sym_53 g d) (j (Fin.last d))
    have e : aux_decl_431 g j = A ⊔ B := by
      refine le_antisymm (iSup_le fun l => ?_)
        (sup_le (iSup_le fun l => le_iSup_of_le l.castSucc le_rfl)
          (le_iSup_of_le (Fin.last d) le_rfl))
      refine Fin.lastCases le_sup_right (fun l => le_sup_left.trans' (le_iSup_of_le l le_rfl)) l
    have hA : A ≤ aux_decl_431 g fun _ : Fin d => m + 1 := by
      change aux_decl_431 g (fun l : Fin d => j l.castSucc) ≤ _
      rw [SubmoduleLinearMapNs8.aux_lt_lem_1280, SubmoduleLinearMapNs8.aux_lt_lem_1280]
      exact SubmoduleLinearMapNs8.aux_le_lem_10295 fun l => by split_ifs <;> omega
    have aux_sym_9193 : A ⊓ B = ⊥ := eq_bot_iff.2 <| (aux_lem_16588 g d).inf_eq_bot ▸ inf_le_inf hA
      ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨d, Set.mem_Ici.2 le_rfl, rfl⟩)))
    have := aux_eq_lem_2468 (N := A) (N' := B) (aux_lem_22331 g _) (aux_lem_21026 _ _)
    rw [← e, aux_sym_9193, aux_eq_zero_lem_972 le_rfl, add_zero] at this
    rw [this, Fin.sum_univ_castSucc, ← ih fun l => hj _, ← aux_eq_lem_9409 g d (hj _)]

theorem aux_eq_lem_9765 {a : aux_sym_7019 p m} (ha : auxDef_11798 a) {i : ℕ} (hi : i ≤ m + 1) : auxDef_5109 (aux_decl_292 a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact aux_eq_lem_9409 g 0 hi

theorem aux_eq_lem_11504 (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    auxDef_5109 N A' = auxDef_5109 (N ⊓ A) ⊥ ∧ auxDef_5109 ⊤ (N ⊔ A') = auxDef_5109 A N := by
  have aux_sym_9193 : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
  have key : A ⊓ (N ⊔ A') = A ⊓ N := by
    have e : N ⊔ A' = N ⊓ A ⊔ A' := le_antisymm
      (sup_le (hN.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right)
      (sup_le_sup_right inf_le_left _)
    rw [e, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
  refine ⟨?_, ?_⟩
  · rw [← aux_eq_lem_14021 N A']
    nth_rw 1 [hN]
    rw [aux_eq_lem_14629, ← aux_eq_lem_14021, aux_sym_9193]
  · rw [← show A ⊔ (N ⊔ A') = ⊤ from top_unique (h.sup_eq_top ▸ sup_le_sup_left le_sup_right A),
      aux_eq_lem_14629, ← aux_eq_lem_14021, key, aux_eq_lem_14021]

end aux_sym_4249.AuxNs4096
