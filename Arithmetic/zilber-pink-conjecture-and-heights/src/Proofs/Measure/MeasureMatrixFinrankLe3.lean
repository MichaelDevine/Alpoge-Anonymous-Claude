module

public import Proofs.Measure.MeasureSubmoduleLinearMap18

public import Proofs.Matrix.MatrixFinrankSubmodule15

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945 (auxDef_4147 aux_eq_lem_9168 sum_eq_lem_396 finset_eq_of_submodule_lem finrank_eq_lem_46 of_finset_lem_100)
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945 (aux_lem_14983 aux_lem_10691 aux_lem_6645 aux_lem_2273 matrix_lem_136 finset_eq_lem_89)
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945 (aux_sym_1381 mem_of_finset_lem_27 aux_sym_251 eq_of_finset_lem_221)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (zmod_eq_lem_14)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : aux_sym_2902 p j} {s s' : Finset ℕ}
  {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)}

namespace aux_sym_7945
open _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945

theorem aux_le_lem_115 (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def aux_sym_205 : aux_sym_2902 p j →* AuxNs4788 (ZMod p) := (zmod_eq_lem_14 (p := p) (n := j)).choose

private theorem aux_lem_20090 : Function.Surjective (aux_sym_205 (p := p) (j := j)) ∧
    (∀ (g : aux_sym_2902 p j) a, (aux_sym_205 g).1 (zmodDef_53 a) = zmodDef_53 (g.1 a)) ∧
    ∀ h m, AuxNs4788.AuxStruct101 h m → ∃ g : aux_sym_2902 p j, aux_sym_205 g = h ∧ AuxNs4788.AuxStruct101 g m :=
  (zmod_eq_lem_14 (p := p) (n := j)).choose_spec

theorem aux_eq_lem_1363 (g : aux_sym_2902 p j) (a : aux_sym_7019 p j) : (aux_sym_205 g).1 (zmodDef_53 a) = zmodDef_53 (g.1 a) :=
  aux_lem_20090.2.1 g a

theorem aux_lem_477 {h : AuxNs4788 (ZMod p)} (hh : AuxNs4788.AuxStruct101 h d) :
    ∃ g : aux_sym_2902 p j, aux_sym_205 g = h ∧ AuxNs4788.AuxStruct101 g d :=
  aux_lem_20090.2.2 h d hh

theorem zmod_eq_lem_244 (n : ℕ) : aux_sym_1611 p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [aux_sym_1611, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p j.succ_ne_zero)]

theorem zmod_eq_lem_151 (x : ZMod p) : aux_sym_1611 p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [zmod_eq_lem_244, ZMod.natCast_zmod_val]

theorem aux_eq_lem_11311 (a : aux_sym_7019 p j) (l : ℕ) : zmodDef_53 a l = aux_sym_1611 p 0 (a l) := rfl

theorem finsupp_eq_lem_118 (l : ℕ) : zmodDef_53 (aux_sym_253 l : aux_sym_7019 p j) = Finsupp.single l 1 := by
  ext m; rw [aux_eq_lem_11311, aux_sym_253, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · exact_mod_cast zmod_eq_lem_244 (p := p) (j := j) 1
  · exact_mod_cast zmod_eq_lem_244 (p := p) (j := j) 0

theorem aux_eq_lem_8300 (a b : aux_sym_7019 p j) : zmodDef_53 (a + b) = zmodDef_53 a + zmodDef_53 b := by
  ext l; simp only [aux_eq_lem_11311, Finsupp.add_apply, aux_sym_1907]

theorem eq_of_zmod_lem_286 (c : ZMod (p ^ (j + 1))) (a : aux_sym_7019 p j) :
    zmodDef_53 (c • a) = aux_sym_1611 p 0 c • zmodDef_53 a := by
  ext l; simp only [aux_eq_lem_11311, Finsupp.smul_apply, smul_eq_mul, aux_sym_2518]

private theorem aux_eq_lem_6159 (a b : aux_sym_7019 p j) : zmodDef_53 (a - b) = zmodDef_53 a - zmodDef_53 b :=
  eq_sub_of_add_eq (by rw [← aux_eq_lem_8300, sub_add_cancel])

theorem aux_surjective_lem_77 : Function.Surjective (zmodDef_53 : aux_sym_7019 p j → auxDef_270 p) := fun x =>
  ⟨x.mapRange (fun c => (c.val : ZMod (p ^ (j + 1)))) (by simp), by
    ext l; rw [aux_eq_lem_11311, Finsupp.mapRange_apply, zmod_eq_lem_151]⟩

theorem zmod_mem_lem_4 {a : aux_sym_7019 p j} (h : a.support ⊆ s) : zmodDef_53 a ∈ aux_sym_251 (ZMod p) s :=
  aux_sym_1381.2 (Finsupp.support_mapRange.trans h)

theorem finsupp_eq_lem_134 (g : aux_sym_2902 p j) (l : ℕ) :
    (aux_sym_205 g).1 (Finsupp.single l 1) = zmodDef_53 (aux_sym_53 g l) := by
  rw [← finsupp_eq_lem_118, aux_eq_lem_1363]

theorem aux_ne_zero_lem_581 (g : aux_sym_2902 p j) (l : ℕ) : zmodDef_53 (aux_sym_53 g l) ≠ 0 := by
  rw [← finsupp_eq_lem_134, LinearEquiv.map_ne_zero_iff]
  exact Finsupp.single_ne_zero.2 one_ne_zero

theorem aux_lem_6003 (hg : AuxNs4788.AuxStruct101 g d) : AuxNs4788.AuxStruct101 (aux_sym_205 g) d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rw [finsupp_eq_lem_134, aux_sym_53, hg.1 l hl, ← aux_sym_253, finsupp_eq_lem_118]
  · rw [finsupp_eq_lem_134]
    exact Finsupp.support_mapRange.trans (hg.2 l hl)

theorem aux_le_lem_2622 {d d' : ℕ} (h : d ≤ d') : aux_sym_7833 p d ≤ aux_sym_7833 p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

private theorem submodule_zmod_lem_6 (g : aux_sym_2902 p j) (s : Finset ℕ) :
    Submodule.span (ZMod p) ((fun l => zmodDef_53 (aux_sym_53 g l)) '' s) =
      (aux_sym_251 (ZMod p) s).map (aux_sym_205 g).1.toLinearMap := by
  rw [eq_of_finset_lem_221, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ => (finsupp_eq_lem_134 g l).symm)

theorem zmod_finset_iff_lem : AuxNs464 g s d AuxStruct50 ↔
    AuxNs4788.AuxStruct101 g d ∧ s ⊆ Finset.range d ∧ AuxStruct50 = (aux_sym_251 (ZMod p) s).map (aux_sym_205 g).1.toLinearMap := by
  rw [AuxNs464, submodule_zmod_lem_6]

theorem finset_lem_72 (hg : AuxNs4788.AuxStruct101 g d) : AuxNs464 g (Finset.range d) d (aux_sym_7833 p d) :=
  zmod_finset_iff_lem.2 ⟨hg, subset_rfl, (finset_eq_lem_89 (aux_lem_6003 hg)).symm⟩

theorem aux_lem_21194 (hg : AuxNs4788.AuxStruct101 g d) : AuxNs464 g ∅ d ⊥ :=
  ⟨hg, Finset.empty_subset _, by rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]⟩

theorem submodule_zmod_lem_7 (hg : AuxNs4788.AuxStruct101 g d) {i : ℕ} (hi : i < d) :
    AuxNs464 g {i} d (Submodule.span (ZMod p) {zmodDef_53 (aux_sym_53 g i)}) :=
  ⟨hg, Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi), by
    rw [Finset.coe_singleton, Set.image_singleton]⟩

end aux_sym_7945

open aux_sym_7945

namespace AuxNs464

theorem finrank_zmod_eq_lem_2 (h : AuxNs464 g s d AuxStruct50) : Module.finrank (ZMod p) AuxStruct50 = s.card := by
  obtain ⟨-, -, rfl⟩ := zmod_finset_iff_lem.1 h
  rw [LinearEquiv.finrank_map_eq, finrank_eq_lem_46]

theorem mono (h : AuxNs464 g s d AuxStruct50) {d' : ℕ} (hd : d ≤ d') : AuxNs464 g s d' AuxStruct50 :=
  ⟨aux_lem_6645 h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩

theorem aux_decl_213 (h : AuxNs464 g s d AuxStruct50) (h' : AuxNs464 g s' d h_step_46006) :
    AuxNs464 g (s ∪ s') d (AuxStruct50 ⊔ h_step_46006) :=
  ⟨h.1, Finset.union_subset h.2.1 h'.2.1, by
    rw [h.2.2, h'.2.2, Finset.coe_union, Set.image_union, Submodule.span_union]⟩

theorem aux_decl_208 (h : AuxNs464 g s d AuxStruct50) (h' : AuxNs464 g s' d h_step_46006) :
    AuxNs464 g (s ∩ s') d (AuxStruct50 ⊓ h_step_46006) := by
  obtain ⟨hg, hs, rfl⟩ := zmod_finset_iff_lem.1 h
  obtain ⟨-, -, rfl⟩ := zmod_finset_iff_lem.1 h'
  refine zmod_finset_iff_lem.2 ⟨hg, Finset.inter_subset_left.trans hs, ?_⟩
  rw [← Submodule.map_inf _ (aux_sym_205 g).1.injective, aux_sym_251, aux_sym_251, aux_sym_251, Finset.coe_inter,
    Finsupp.supported_inter]

theorem move (h : AuxNs464 g s d AuxStruct50) (hg : AuxNs4788.AuxStruct101 g' d)
    (e : ∀ a, zmodDef_53 a ∈ AuxStruct50 ↔ zmodDef_53 (g'.1 a) ∈ h_step_46006) : AuxNs464 (g' * g) s d h_step_46006 := by
  refine ⟨aux_lem_2273 hg h.1, h.2.1, ?_⟩
  have key : h_step_46006 = AuxStruct50.map (aux_sym_205 g').1.toLinearMap := by
    ext w
    rw [Submodule.mem_map_equiv]
    obtain ⟨a, ha⟩ := aux_surjective_lem_77 (j := j) ((aux_sym_205 g').1.symm w)
    have hw : w = zmodDef_53 (g'.1 a) := by rw [← aux_eq_lem_1363, ha, LinearEquiv.apply_symm_apply]
    rw [← ha, e a, hw]
  rw [key, h.2.2, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ => aux_eq_lem_1363 g' (aux_sym_53 g l))

end AuxNs464

theorem finset_exists_of_submodule_zmod_lem {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)} {d : ℕ} (h : AuxStruct50 ≤ aux_sym_7833 p d)
    (h' : h_step_46006 ≤ aux_sym_7833 p d) :
    ∃ (g : aux_sym_2902 p j) (s s' : Finset ℕ), AuxNs464 g s d AuxStruct50 ∧ AuxNs464 g s' d h_step_46006 ∧
      AuxNs464 g (s ∪ s') d (AuxStruct50 ⊔ h_step_46006) ∧ AuxNs464 g (s ∩ s') d (AuxStruct50 ⊓ h_step_46006) := by
  obtain ⟨k, s, s', hk, hs, hs', rfl, rfl⟩ := finset_eq_of_submodule_lem h h'
  obtain ⟨g, rfl, hg⟩ := aux_lem_477 (j := j) hk
  have hA := zmod_finset_iff_lem.2 ⟨hg, hs, rfl⟩; have hA' := zmod_finset_iff_lem.2 ⟨hg, hs', rfl⟩
  exact ⟨g, s, s', hA, hA', hA.aux_decl_213 hA', hA.aux_decl_208 hA'⟩

theorem aux_lem_4458 {AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)} {d : ℕ} (h : AuxStruct50 ≤ aux_sym_7833 p d) :
    ∃ (g : aux_sym_2902 p j) (s : Finset ℕ), AuxNs464 g s d AuxStruct50 :=
  let ⟨g, s, _, hA, _⟩ := finset_exists_of_submodule_zmod_lem (j := j) h h; ⟨g, s, hA⟩

namespace aux_sym_7945
open _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945

private theorem zmod_of_finset_lem (s : Finset ℕ) : FiniteDimensional (ZMod p) (aux_sym_251 (ZMod p) s) :=
  Module.Finite.equiv (Finsupp.supportedEquivFinsupp (M := ZMod p) (R := ZMod p) (s : Set ℕ)).symm

attribute [local instance] zmod_of_finset_lem

theorem finset_lt_lem_16 (h : AuxStruct50 ≤ aux_sym_7833 p d) {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0)
    (aux_sym_5150 : a.support ⊆ Finset.range d) :
    ∃ (g : aux_sym_2902 p j) (s : Finset ℕ) (i : ℕ), AuxNs464 g s d AuxStruct50 ∧ i < d ∧ aux_sym_53 g i = a := by
  obtain ⟨g₀, s, s', hA, hA', -, -⟩ :=
    finset_exists_of_submodule_zmod_lem (j := j) h ((Submodule.span_singleton_le_iff_mem _ _).2 (zmod_mem_lem_4 aux_sym_5150))
  obtain ⟨i, rfl⟩ : ∃ i, s' = {i} := by
    rw [← Finset.card_eq_one, ← hA'.finrank_zmod_eq_lem_2, finrank_span_singleton ha]
  have hi : i < d := Finset.mem_range.1 (hA'.2.1 (Finset.mem_singleton_self i))
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, c • zmodDef_53 (aux_sym_53 g₀ i) = zmodDef_53 a := by
    have h2 := hA'.2.2; rw [Finset.coe_singleton, Set.image_singleton] at h2
    exact Submodule.mem_span_singleton.1 (h2 ▸ Submodule.mem_span_singleton_self _)
  set v : aux_sym_7019 p j := (g₀⁻¹).1 a with aux_sym_6589
  have hav : g₀.1 v = a := g₀.1.apply_symm_apply a
  have hbv : zmodDef_53 v = c • Finsupp.single i 1 := by
    rw [aux_sym_6589, ← aux_eq_lem_1363, ← hc, map_smul, aux_eq_lem_1363, ← finsupp_eq_lem_118]
    congr 2
    exact g₀.1.symm_apply_apply _
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact ha hc.symm
  have h_step_41242 : aux_sym_1611 p 0 (v i) = c := by simpa [aux_eq_lem_11311] using congrArg (· i) hbv
  set w : aux_sym_7019 p j := v - aux_sym_253 i with hw
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (aux_sym_7019 p j) := Finsupp.lapply i with h_step_40154
  have hunit : IsUnit (1 + ψ w) := by
    rw [h_step_40154, Finsupp.lapply_apply, hw, Finsupp.sub_apply, aux_sym_253, Finsupp.single_eq_same,
      add_sub_cancel]
    exact (aux_sym_8872 _).2 (h_step_41242 ▸ hc0)
  have h_step_43690 : ∀ l, l ≠ i → ψ (Finsupp.single l 1) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (Ne.symm hl)
  have hψ : ∀ᶠ n in Filter.atTop, ψ (Finsupp.single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨i + 1, fun n hn => h_step_43690 n (by omega)⟩
  have h_step_40688 : w ∈ aux_sym_251 (ZMod (p ^ (j + 1))) (Finset.range d) := Submodule.sub_mem _
    (aux_lem_10691 (aux_lem_14983 hA.1) (aux_sym_1381.2 aux_sym_5150)) (mem_of_finset_lem_27 (Finset.mem_range.2 hi))
  set m : aux_sym_2902 p j := auxDef_4147 ψ w hunit hψ
  have hm : AuxNs4788.AuxStruct101 m d := of_finset_lem_100 hunit hψ (fun l hl => h_step_43690 l (by omega)) h_step_40688
  have h_step_54988 : ∀ x, m.1 x = x + ψ x • w := aux_eq_lem_9168 hunit hψ
  have hbw : zmodDef_53 w = (c - 1) • Finsupp.single i 1 := by
    rw [hw, aux_eq_lem_6159, hbv, finsupp_eq_lem_118, sub_smul, one_smul]
  have h_step_9223 : ∀ x ∈ aux_sym_251 (ZMod p) s, (aux_sym_205 m).1 x ∈ aux_sym_251 (ZMod p) s := by
    intro x hx
    obtain ⟨b, rfl⟩ := aux_surjective_lem_77 (j := j) x
    rw [aux_eq_lem_1363, h_step_54988, aux_eq_lem_8300, eq_of_zmod_lem_286, hbw]
    refine Submodule.add_mem _ hx ?_
    by_cases his : i ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_of_finset_lem_27 his))
    · have aux_sym_6026 : zmodDef_53 b i = 0 := Finsupp.notMem_support_iff.1 fun h => his (aux_sym_1381.1 hx h)
      have : aux_sym_1611 p 0 (ψ b) = 0 := by rw [h_step_40154, Finsupp.lapply_apply, ← aux_eq_lem_11311, aux_sym_6026]
      rw [this, zero_smul]; exact Submodule.zero_mem _
  have aux_sym_2720 : (aux_sym_251 (ZMod p) s).map (aux_sym_205 m).1.toLinearMap = aux_sym_251 (ZMod p) s :=
    Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 h_step_9223)
      (by rw [LinearEquiv.finrank_map_eq])
  refine ⟨g₀ * m, s, i, zmod_finset_iff_lem.2 ⟨aux_lem_2273 hA.1 hm, hA.2.1, ?_⟩, hi, ?_⟩
  · rw [(zmod_finset_iff_lem.1 hA).2.2]
    conv_lhs => rw [← aux_sym_2720]
    rw [← Submodule.map_comp, map_mul]
    rfl
  · show g₀.1 (m.1 (aux_sym_253 i)) = a
    rw [h_step_54988, show ψ (aux_sym_253 i) = 1 from Finsupp.single_eq_same, one_smul, hw, add_sub_cancel, hav]

private theorem finset_card_eq_lem_2 {d : ℕ} {s : Finset ℕ} (h : s ⊆ Finset.range d) :
    (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s).card = s.card :=
  Finset.card_bij (fun α _ => (α : ℕ)) (fun _ hα => (Finset.mem_filter.1 hα).2)
    (fun _ _ _ _ e => Fin.ext e)
    (fun l hl => ⟨⟨l, Finset.mem_range.1 (h hl)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩, rfl⟩)

private theorem aux_lem_25296 {d : ℕ} {s s' : Finset ℕ} (h : s ⊆ Finset.range d)
    (h' : s' ⊆ Finset.range d) (hc : s.card = s'.card) :
    ∃ π : Equiv.Perm (Fin d), ∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s := by
  classical
  have e1 : Fintype.card {α : Fin d // (α : ℕ) ∈ s} =
      Fintype.card {α : Fin d // (α : ℕ) ∈ s'} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, finset_card_eq_lem_2 h, finset_card_eq_lem_2 h', hc]
  have e2 : Fintype.card {α : Fin d // ¬(α : ℕ) ∈ s} = Fintype.card {α : Fin d // ¬(α : ℕ) ∈ s'} :=
    by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, e1]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq e1) (Fintype.equivOfCardEq e2), fun α => ?_⟩
  by_cases hα : (α : ℕ) ∈ s
  · simpa [Equiv.subtypeCongr, Equiv.sumCompl, hα] using (Fintype.equivOfCardEq e1 ⟨α, hα⟩).2
  · simpa [Equiv.subtypeCongr, Equiv.sumCompl, hα] using (Fintype.equivOfCardEq e2 ⟨α, hα⟩).2

theorem matrix_lem_41 (h : AuxNs464 g s d AuxStruct50) (h' : AuxNs464 g' s' d AuxStruct50) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧
      (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → aux_sym_1611 p 0 (M α β) = 0) ∧
      ∀ α, aux_sym_53 g' (π α) = ∑ β, M α β • aux_sym_53 g β := by
  obtain ⟨π, hπ⟩ := aux_lem_25296 h.2.1 h'.2.1 (h.finrank_zmod_eq_lem_2.symm.trans h'.finrank_zmod_eq_lem_2)
  have hIn : AuxNs4788.AuxStruct101 (g⁻¹ * g') d := aux_lem_2273 (aux_lem_14983 h.1) h'.1
  refine ⟨π, _, matrix_lem_136 hIn π, hπ, fun α β hα hβ => ?_, fun α => ?_⟩
  · have hmem : zmodDef_53 (aux_sym_53 g' (π α)) ∈ AuxStruct50 :=
      h'.2.2 ▸ Submodule.subset_span ⟨_, Finset.mem_coe.2 ((hπ α).2 hα), rfl⟩
    obtain ⟨y, hy, h_step_42552⟩ := (zmod_finset_iff_lem.1 h).2.2 ▸ hmem
    have h_step_23599 : zmodDef_53 ((g⁻¹ * g').1 (Finsupp.single (π α) 1)) = y := by
      show zmodDef_53 ((g⁻¹).1 (aux_sym_53 g' (π α))) = y
      rw [← aux_eq_lem_1363, ← h_step_42552, LinearEquiv.coe_coe, map_inv]
      exact (aux_sym_205 g).1.symm_apply_apply y
    show zmodDef_53 ((g⁻¹ * g').1 (Finsupp.single (π α) 1)) β = 0
    rw [h_step_23599]
    exact Finsupp.notMem_support_iff.1 fun hb => hβ (aux_sym_1381.1 hy hb)
  · have hx := sum_eq_lem_396
      (aux_lem_10691 hIn (mem_of_finset_lem_27 (R := ZMod (p ^ (j + 1))) (Finset.mem_range.2 (π α).2)))
    calc aux_sym_53 g' (π α) = g.1 ((g⁻¹ * g').1 (aux_sym_253 (π α))) := (g.1.apply_symm_apply _).symm
      _ = _ := by
        conv_lhs => rw [hx]
        rw [map_sum]
        exact Finset.sum_congr rfl fun β _ => map_smul _ _ _

theorem linear_map_finset_iff_lem {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) :
    ∃ (g : aux_sym_2902 p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, aux_sym_53 g l = aux_sym_253 l) ∧ aux_sym_53 g i = aux_sym_253 i ∧
    (∀ l, (aux_sym_53 g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d →
      AuxNs464 g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ aux_sym_7833 p d) := by
  classical
  obtain ⟨h_step_1004, hfin⟩ := hφ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hfin
  set t := (Finset.range N).filter fun l => φ (Finsupp.single l 1) ≠ 0 with ht
  have hmem : ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 := fun l => by
    rw [ht, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨not_le.1 fun hl => h (hN l hl), h⟩⟩
  obtain ⟨i, hi⟩ : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    refine h_step_1004 (Finsupp.basisSingleOne.ext fun l => ?_)
    rw [Finsupp.coe_basisSingleOne, LinearMap.zero_apply]
    exact not_not.1 fun h => by simpa [h0] using (hmem l).2 h
  have h_step_5317 : φ (Finsupp.single i 1) ≠ 0 := (hmem i).1 hi
  set c : ℕ → ZMod (p ^ (j + 1)) := Function.update (fun l =>
    ((-φ (Finsupp.single l 1) / φ (Finsupp.single i 1) : ZMod p).val : ZMod (p ^ (j + 1)))) i 0
  have hci : c i = 0 := Function.update_self ..
  have aux_sym_446 : ∀ l, l ≠ i →
      c l = ((-φ (Finsupp.single l 1) / φ (Finsupp.single i 1) : ZMod p).val : _) :=
    fun l hl => Function.update_of_ne hl ..
  have hc0 : ∀ l, l ∉ t → c l = 0 := fun l hl => by
    rw [aux_sym_446 l fun h => hl (h ▸ hi), not_not.1 (mt (hmem l).2 hl), neg_zero, zero_div,
      ZMod.val_zero, Nat.cast_zero]
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (aux_sym_7019 p j) := Finsupp.linearCombination _ c with h_step_40154
  have hψs : ∀ l, ψ (Finsupp.single l 1) = c l := fun l => by
    rw [h_step_40154, Finsupp.linearCombination_single, one_smul]
  have hunit : IsUnit (1 + ψ (aux_sym_253 i)) := by rw [aux_sym_253, hψs, hci, add_zero]; exact isUnit_one
  have hψ : ∀ᶠ n in Filter.atTop, ψ (Finsupp.single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨N, fun n hn => by
      rw [hψs, hc0 n fun h => (hmem n).1 h (hN n hn)]⟩
  set g : aux_sym_2902 p j := auxDef_4147 ψ (aux_sym_253 i) hunit hψ
  have hfr : ∀ l, aux_sym_53 g l = aux_sym_253 l + c l • aux_sym_253 i := fun l => by rw [aux_sym_53, aux_eq_lem_9168, aux_sym_253, hψs]
  have h_step_27323 : aux_sym_53 g i = aux_sym_253 i := by rw [hfr, hci, zero_smul, add_zero]
  have hsupp : ∀ l, (aux_sym_53 g l).support ⊆ {l, i} := fun l => by
    rw [hfr]
    refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_)
    · exact Finsupp.support_single_subset.trans (by simp)
    · exact Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp))
  refine ⟨g, i, t, hi, hmem, fun l hl => ?_, h_step_27323, hsupp, fun d htd => ?_⟩
  · rw [hfr, hc0 l hl, zero_smul, add_zero]
  have aux_sym_8526 : i < d := Finset.mem_range.1 (htd hi)
  have hIn : AuxNs4788.AuxStruct101 g d := of_finset_lem_100 hunit hψ
    (fun l hl => by rw [hψs, hc0 l fun h => by have := Finset.mem_range.1 (htd h); omega])
    (mem_of_finset_lem_27 (Finset.mem_range.2 aux_sym_8526))
  refine ⟨hIn, Finset.erase_subset _ _, ?_⟩
  have : FiniteDimensional (ZMod p) (aux_sym_7833 p d) := zmod_of_finset_lem _
  refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).symm
  · rintro _ ⟨l, hl, rfl⟩
    have hl' := Finset.mem_erase.1 (Finset.mem_coe.1 hl)
    refine ⟨?_, zmod_mem_lem_4 ((hsupp l).trans ?_)⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only
      rw [hfr, aux_eq_lem_8300, eq_of_zmod_lem_286, finsupp_eq_lem_118, aux_sym_253, finsupp_eq_lem_118, aux_sym_446 l hl'.1, zmod_eq_lem_151, map_add,
        map_smul, smul_eq_mul]
      field_simp
      ring
    · simp [Finset.insert_subset_iff, Finset.mem_range.1 hl'.2, aux_sym_8526]
  · have hlt : LinearMap.ker φ ⊓ aux_sym_7833 p d < aux_sym_7833 p d := lt_of_le_of_ne inf_le_right fun h =>
      h_step_5317 (show Finsupp.single i (1 : ZMod p) ∈ LinearMap.ker φ ⊓ aux_sym_7833 p d by
        rw [h]; exact mem_of_finset_lem_27 (Finset.mem_range.2 aux_sym_8526)).1
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 : Module.finrank (ZMod p) (aux_sym_7833 p d) = d := by
      rw [show aux_sym_7833 p d = aux_sym_251 (ZMod p) (Finset.range d) from rfl, finrank_eq_lem_46, Finset.card_range]
    rw [submodule_zmod_lem_6, LinearEquiv.finrank_map_eq, finrank_eq_lem_46,
      Finset.card_erase_of_mem (Finset.mem_range.2 aux_sym_8526), Finset.card_range]
    omega

end aux_sym_7945

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
