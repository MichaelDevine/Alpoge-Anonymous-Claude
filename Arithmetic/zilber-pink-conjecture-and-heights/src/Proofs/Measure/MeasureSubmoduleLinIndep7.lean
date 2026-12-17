module

public import Proofs.Measure.MeasureSubmoduleLinearMapEqZero5

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxStruct247 aux_eq_zero_lem_579 AuxNs5229 AuxNs6406 AuxNs4788 H)
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs112 eq_zero_of_finset_lem_24 aux_lem_18682 finsuppDef_53 aux_eq_lem_4425 aux_sym_48)
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_7793 eq_of_zmod_lem_98 of_zmod_lem_116 of_lin_indep_zmod_lem_2 aux_sym_3104)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4788
export _root_.aux_sym_4249.aux_sym_1256.AuxNs4788 (AuxStruct101 eventually_filter_lem_39)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2909 (comp)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

namespace aux_sym_2444

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {ι : ℕ ↪ ℕ}

theorem AuxNs381.mono {s t : Finset ℕ} {φ : AuxNs781 p} (h : AuxNs381 s φ) (hst : s ⊆ t) :
    AuxNs381 t φ := fun l hl => h l fun hls => hl (hst hls)

theorem eventually_filter_lem {φ : AuxNs781 p} (h : AuxNs5229 p φ) :
    ∀ᶠ n in atTop, AuxNs381 (Finset.range n) φ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h.2
  exact Filter.eventually_atTop.2 ⟨N, fun n hn l hl => hN l (by simp at hl; omega)⟩

private theorem finset_exists_lem_13 {s : Finset ℕ} {φ : AuxNs781 p} (h : AuxNs381 s φ) :
    ∃ n, AuxNs381 (Finset.range n) φ :=
  ⟨s.sup id + 1, h.mono fun _ hl =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hl))⟩

theorem AuxNs381.of_finset_lem_238 {s : Finset ℕ} {φ : AuxNs781 p} (h : AuxNs381 s φ) (h₀ : φ ≠ 0) : AuxNs5229 p φ :=
  let ⟨n, hn⟩ := finset_exists_lem_13 h
  ⟨h₀, Filter.eventually_atTop.2 ⟨n, fun m hm => hn m (by simpa using hm)⟩⟩

theorem aux_lem_30007 (l : ℕ) : AuxNs381 {l} (finsuppDef_53 p l) := fun m hm => by
  simp_all [finsuppDef_53]

def finsetDef_189 (W : zmodPrimeDef_17 p) (ι : ℕ ↪ ℕ) (φ : AuxNs781 p) : W.M.F :=
  finsetDef_401 W ι (Finset.range (sInf {n | AuxNs381 (Finset.range n) φ})) φ

theorem eq_of_finset_lem_116 [W.IsDense] {s : Finset ℕ} {φ : AuxNs781 p} (h : AuxNs381 s φ) :
    finsetDef_189 W ι φ = finsetDef_401 W ι s φ := eq_of_finset_lem_99 (Nat.sInf_mem (finset_exists_lem_13 h)) h

theorem aux_eq_lem_8029 [W.IsDense] (l : ℕ) : finsetDef_189 W ι (finsuppDef_53 p l) = finsetDef_215 W (aux_decl_51 p ι {l}) := by
  have h0 : aux_sym_9505 W (aux_sym_4531 ι (hyp {l} (finsuppDef_53 p l))) = aux_sym_9505 W (fun _ : aux_sym_1797 => ()) := by
    refine aux_eq_lem_12077 (fun ω ω' _ => funext fun d => ?_) fun _ _ _ => rfl
    have hd : d.1 = 0 := Finsupp.ext fun m => by
      by_cases hm : m = l
      · subst hm; simpa [finsuppDef_53] using d.2.2
      · exact Finsupp.notMem_support_iff.1 fun h => hm (by simpa using d.2.1 h)
    simp [aux_sym_4531, hd, aux_sym_198]
  rw [eq_of_finset_lem_116 (aux_lem_30007 l), finsetDef_401, h0, aux_eq_zero_lem_579, aux_sym_3680]

theorem aux_eq_lem_14731 (l : ℕ) : aux_sym_9505 W (aux_sym_198 p ι (e p l)) = aux_sym_9505 W (aux_sym_9859 (aux_decl_51 p ι {l})) := by
  refine aux_eq_lem_12077 (fun ω ω' h => ?_) fun ω ω' h => (iff_of_finset_lem_39 ι).2 fun m hm => ?_
  · simpa [e, finsupp_eq_lem_8] using (iff_of_finset_lem_39 ι (s := {l})).1 h l (Finset.mem_singleton_self l)
  · simpa [Finset.mem_singleton.1 hm, e, finsupp_eq_lem_8] using h

def aux_sym_9758 (ι : ℕ ↪ ℕ) : AuxNs6406 p →* auxDef_4947 :=
  (aux_sym_7793 p ι).comp (Subgroup.inclusion (show AuxNs6406 p ≤ AuxNs4788 (ZMod p) from fun _ h => h))

theorem aux_eq_lem_9483 (g : AuxNs6406 p) (d : auxDef_270 p) : aux_decl_574 (aux_sym_9758 ι g) (aux_sym_198 p ι d) = aux_sym_198 p ι (g.1 d) :=
  eq_of_zmod_lem_98 ι aux_le_lem_115 _ d

def aux_sym_47 (W : zmodPrimeDef_17 p) (ι : ℕ ↪ ℕ) : AuxStruct247 (AuxNs6406 p) W.M where
  hom := (W.act.aux_sym_254 (aux_sym_9758 ι)).hom
  one := (W.act.aux_sym_254 (aux_sym_9758 ι)).one
  mul := (W.act.aux_sym_254 (aux_sym_9758 ι)).mul
  aux_sym_6360 g := W.fld_1840 (aux_sym_9758 ι g)

theorem aux_eq_lem_13981 (g : AuxNs6406 p) (y : W.M.F) : (aux_sym_47 W ι).aux_sym_4638 g y = aux_sym_9758 ι g • y := rfl

theorem of_zmod_lem_157 {g : AuxNs4788 (ZMod p)} {n : ℕ} (hg : AuxNs4788.AuxStruct101 g n) {d : auxDef_270 p} (hd : aux_sym_5910 p n d) :
    aux_sym_5910 p n (g.1 d) := by
  have hle : Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range n) : Set ℕ) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range n) : Set ℕ)).comap
        ((g : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p) : auxDef_270 p →ₗ[ZMod p] auxDef_270 p) := by
    nth_rw 1 [Finsupp.supported_eq_span_single]
    exact Submodule.span_le.2 fun _ ⟨l, hl, e⟩ =>
      e ▸ Finset.coe_subset.2 (hg.2 l (Finset.mem_range.1 hl))
  exact Finset.coe_subset.1 (hle ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 hd)))

theorem aux_eq_lem_7279 [W.IsDense] (g : AuxNs6406 p) {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) :
    aux_sym_9758 ι g • finsetDef_189 W ι φ = finsetDef_189 W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  let inc := Subgroup.inclusion (show AuxNs6406 p ≤ AuxNs4788 (ZMod p) from fun _ h => h)
  obtain ⟨n, hg, hg', hn⟩ := ((AuxNs4788.eventually_filter_lem_39 (inc g)).and
    ((AuxNs4788.eventually_filter_lem_39 (inc g⁻¹)).and (eventually_filter_lem hφ))).exists
  have hn' : AuxNs381 (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := fun l hl => by
    have hfix : g.1.symm (Finsupp.single l 1) = Finsupp.single l 1 := hg'.1 l (by simpa using hl)
    simpa [hfix] using hn l hl
  rw [eq_of_finset_lem_116 hn, eq_of_finset_lem_116 hn', eq_of_finset_lem_301, finsetDef_401,
    eq_of_finset_lem_134 (g := aux_sym_9758 ι g) (I := aux_decl_51 p ι (Finset.range n)) (of_zmod_lem_116 ι aux_le_lem_115 hg)]
  congr 1
  refine aux_eq_lem_12077 (fun ω ω' h => funext fun d => ?_) (fun ω ω' h => funext fun d => ?_)
  · have key := congrFun h ⟨g.1 d.1, of_zmod_lem_157 hg d.2.1, by simpa using d.2.2⟩
    have e := congrFun (aux_eq_lem_9483 (ι := ι) g d.1)
    simp only [aux_sym_4531, aux_decl_574, Function.comp] at key e ⊢
    rwa [e, e]
  · have key := congrFun h ⟨g.1.symm d.1, of_zmod_lem_157 hg' d.2.1, d.2.2⟩
    have e := congrFun (aux_eq_lem_9483 (ι := ι) g (g.1.symm d.1))
    simp only [aux_sym_4531, aux_decl_574, Function.comp, LinearEquiv.apply_symm_apply] at key e ⊢
    rwa [← e, ← e]

theorem eq_of_zmod_lem_156 {c : ZMod p} (hc : c ≠ 0) (φ : AuxNs781 p) : finsetDef_189 W ι (c • φ) = finsetDef_189 W ι φ := by
  have hs : {n | AuxNs381 (Finset.range n) (c • φ)} = {n | AuxNs381 (Finset.range n) φ} := by
    ext n; simp [AuxNs381, hc]
  have hh : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by ext d; simp [hyp, hc]
  rw [finsetDef_189, finsetDef_189, hs, finsetDef_401, finsetDef_401, hh]

theorem aux_lem_22160 {d : auxDef_270 p} (hd : d ≠ 0) : AuxNs2909 (aux_sym_198 p ι d) :=
  AuxNs2909.comp (of_lin_indep_zmod_lem_2 ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))
    (aux_lem_18682 (Equiv.funUnique Unit _))

theorem aux_lem_10183 {d d' : auxDef_270 p} (h : LinearIndependent (ZMod p) ![d, d']) :
    AuxNs2909 (aux_sym_352 (aux_sym_198 p ι d) (aux_sym_198 p ι d')) :=
  AuxNs2909.comp (of_lin_indep_zmod_lem_2 ι ![d, d'] h) (aux_lem_18682 (finTwoArrowEquiv _))

theorem lin_indep_zmod_lem_2 : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun s t hst => by
    simpa [e] using And.intro (congrArg (· 0) hst) (congrArg (· 1) hst)

theorem aux_sym_1269 {c : ZMod p} (hc : c ≠ 0) (E : aux_sym_1797 → ZMod p) : aux_sym_9505 W (fun ω => c * E ω) = aux_sym_9505 W E :=
  aux_eq_lem_12077 (fun _ _ h => by simp only [h]) fun _ _ h => mul_left_cancel₀ hc h

theorem of_lin_indep_zmod_lem {d d' : auxDef_270 p} (h : LinearIndependent (ZMod p) ![d, d']) :
    aux_sym_9505 W (aux_sym_198 p ι (d + d')) ⊞₂ aux_sym_9505 W (aux_sym_198 p ι d') =
      aux_sym_9505 W (aux_sym_198 p ι d) ⊞₂ aux_sym_9505 W (aux_sym_198 p ι d') := by
  have h' := LinearIndependent.pair_add_left_iff.2 h
  rw [← (aux_sym_9780 (aux_sym_3104.1 (aux_lem_10183 (ι := ι) h')).2.2).1,
    ← (aux_sym_9780 (aux_sym_3104.1 (aux_lem_10183 (ι := ι) h)).2.2).1]
  refine aux_eq_lem_12077 (fun ω ω' e => ?_) (fun ω ω' e => ?_) <;>
    simp only [aux_sym_352, Prod.mk.injEq, aux_lem_32335] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩

variable [W.IsDense]

theorem eq_of_zmod_lem_267 {φ : AuxNs781 p} (hφ : AuxNs381 {0, 1} φ) {d : auxDef_270 p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 →
      ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    finsetDef_189 W ι φ = aux_sym_9505 W (aux_sym_198 p ι d) ⊞₂ finsetDef_215 W (aux_decl_51 p ι {0, 1}) := by
  have hsub : hyp {0, 1} φ ⊆ Submodule.span (ZMod p) {d} := by
    intro d' hd'
    have h_step_31253 : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
      ext (_ | _ | l) <;> simp [e]
      exact Finsupp.notMem_support_iff.1 fun h => by simpa using hd'.1 h
    obtain ⟨c, hc⟩ := span (d' 0) (d' 1) (by rw [← h_step_31253]; exact hd'.2)
    exact Submodule.mem_span_singleton.2 ⟨c, hc.trans h_step_31253.symm⟩
  rw [eq_of_finset_lem_116 hφ, finsetDef_401, eq_of_submodule_zmod_lem_6 hd hsub]

omit [W.IsDense] in
private theorem aux_eq_lem_11881 {n n' x y : W.M.F} (h : n ⊞₂ n' = 0) (hx : aux_sym_10020.aux_sym_5591 n n' x)
    (hy : aux_sym_10020.aux_sym_5591 n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n) = ((x ⊞₂ y) ⊞₂ n) ⊞₂ n := by
  rw [← aux_sym_10020.aux_sym_5591.aux_lem_58 h (hx.box h (aux_lem_7677 h)) hy, aux_sym_7494 (x ⊞₂ n) y,
    ← aux_sym_10020.aux_sym_5591.aux_lem_58 h hy hx, aux_sym_7494 y x]

theorem aux_lem_4501 : finsetDef_189 W ι (finsuppDef_53 p 0 + finsuppDef_53 p 1) ⊞₂ finsetDef_189 W ι (finsuppDef_53 p 1) =
    finsetDef_189 W ι (finsuppDef_53 p 0) ⊞₂ finsetDef_189 W ι (finsuppDef_53 p 1) := by
  have s0 : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s1 : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have aux_sym_10768 : ((-1 : ZMod p) • e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_smul.trans s1) s0)
  have hA := eq_of_zmod_lem_267 (W := W) (ι := ι) (φ := finsuppDef_53 p 0 + finsuppDef_53 p 1) (fun l hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [finsuppDef_53, Ne.symm hl.1, Ne.symm hl.2]) ⟨aux_sym_10768, by simp [finsuppDef_53, e]⟩ fun a b h => ⟨a, by
      simp [finsuppDef_53, e] at h
      rw [show b = -a by linear_combination h]
      module⟩
  have hB := eq_of_zmod_lem_267 (W := W) (ι := ι) (d := e p 0) ((aux_lem_30007 1).mono (by simp))
    ⟨s0, by simp [finsuppDef_53, e]⟩ fun a b h => ⟨a, by simp [finsuppDef_53, e] at h; simp [h]⟩
  have hC := eq_of_zmod_lem_267 (W := W) (ι := ι) (d := e p 1) ((aux_lem_30007 0).mono (by simp))
    ⟨s1, by simp [finsuppDef_53, e]⟩ fun a b h => ⟨b, by simp [finsuppDef_53, e] at h; simp [h]⟩
  have hi : LinearIndependent (ZMod p) ![(-1 : ZMod p) • e p 1, e p 0] := by
    rw [neg_one_smul, LinearIndependent.pair_neg_left_iff]
    exact LinearIndependent.pair_symm_iff.1 lin_indep_zmod_lem_2
  have aux_sym_2786 := of_finset_lem_244 (W := W) (aux_decl_51 p ι {0, 1})
  have h := (aux_sym_7494 _ _).trans aux_sym_2786
  have par := fun {y : W.M.F} (hy : AuxNs6681 (aux_decl_51 p ι {0, 1}) y) =>
    aux_sym_10020.aux_sym_5591.symm ((aux_sym_2786.aux_sym_6701 _).1 hy.aux_sym_10934)
  rw [hA, hB, hC, aux_eq_lem_11881 h (par (of_finset_lem_204 aux_sym_10768)) (par (of_finset_lem_204 s0)),
    aux_eq_lem_11881 h (par (of_finset_lem_204 s1)) (par (of_finset_lem_204 s0)),
    of_lin_indep_zmod_lem hi, aux_eq_lem_4425, aux_sym_1269 (neg_ne_zero.2 one_ne_zero)]

def aux_sym_7810 (W : zmodPrimeDef_17 p) [W.IsDense] (ι : ℕ ↪ ℕ) : AuxNs112 (aux_sym_47 W ι) where
  F d := aux_sym_9505 W (aux_sym_198 p ι d)
  H := finsetDef_189 W ι
  fld_196 g d _ := by rw [aux_eq_lem_13981, aux_sym_7913 _ (aux_lem_4491 d), aux_eq_lem_9483]
  fld_2958 g _ hφ := aux_eq_lem_7279 g hφ
  aux_sym_3689 c d hc := by rw [aux_eq_lem_4425, aux_sym_1269 hc]
  aux_sym_6056 _ φ hc := eq_of_zmod_lem_156 hc φ
  mean := (aux_lem_13361 (aux_lem_4491 _)).aux_sym_181
  aux_sym_2786 := by
    rw [aux_eq_lem_14731, aux_eq_lem_8029]
    exact of_finset_lem_244 _
  aux_sym_4337 := (aux_sym_9780 (aux_sym_3104.1 (aux_lem_10183 lin_indep_zmod_lem_2)).2.2).2
  fld_2261 := by
    rw [aux_eq_lem_8029]
    exact eq_zero_of_finset_lem_24 (aux_lem_15025 ι (by simp)) (aux_lem_13361 (aux_lem_4491 _))
      (of_finset_lem_204 Finsupp.support_single_subset) (of_finset_lem_296 _)
  fld_1046 := by
    rw [aux_eq_lem_8029, aux_eq_lem_8029]
    exact eq_zero_of_finset_lem_24 (aux_lem_15025 ι (by simp)) (of_finset_lem_215 _) (of_finset_lem_296 _) (of_finset_lem_296 _)
  aux_sym_4246 := of_lin_indep_zmod_lem lin_indep_zmod_lem_2
  fld_2887 := aux_lem_4501

end aux_sym_2444

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
