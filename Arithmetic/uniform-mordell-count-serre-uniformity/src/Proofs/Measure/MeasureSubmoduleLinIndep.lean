module

public import Proofs.Measure.MeasureSubmoduleLinearMapEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
namespace aux_sym_2444
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {ι : ℕ ↪ ℕ}

theorem AuxNs381.mono {s t : Finset ℕ} {φ : AuxNs781 p} (h : AuxNs381 s φ) (hst : s ⊆ t) : AuxNs381 t φ :=
  fun l hl => h l fun hs => hl (hst hs)
theorem eventually_filter_lem {φ : AuxNs781 p} (h : AuxNs5229 p φ) : ∀ᶠ n in atTop, AuxNs381 (Finset.range n) φ :=
  (eventually_forall_ge_atTop.2 h.2).mono fun _ => finset_finsupp_iff_lem.2
theorem AuxNs381.of_finset_lem_238 {s : Finset ℕ} {φ : AuxNs781 p} (h : AuxNs381 s φ) (h₀ : φ ≠ 0) : AuxNs5229 p φ :=
  ⟨h₀, Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem.mono h⟩
theorem aux_lem_30007 (l : ℕ) : AuxNs381 {l} (finsuppDef_53 p l) := fun m hm => by
  simp [finsuppDef_53, Finsupp.single_eq_of_ne' (by simpa using hm : m ≠ l)]

def finsetDef_189 (W : zmodPrimeDef_17 p) (ι : ℕ ↪ ℕ) (φ : AuxNs781 p) : W.M.F :=
  finsetDef_401 W ι (Finset.range (sInf {n | AuxNs381 (Finset.range n) φ})) φ
theorem eq_of_finset_lem_116 [W.IsDense] {s : Finset ℕ} {φ : AuxNs781 p} (h : AuxNs381 s φ) : finsetDef_189 W ι φ = finsetDef_401 W ι s φ := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  exact eq_of_finset_lem_99 (Nat.sInf_mem (s := {n | AuxNs381 (Finset.range n) φ}) ⟨n, h.mono hn⟩) h
theorem aux_eq_lem_8029 [W.IsDense] (l : ℕ) : finsetDef_189 W ι (finsuppDef_53 p l) = finsetDef_215 W (aux_decl_51 p ι {l}) := by
  rw [eq_of_finset_lem_116 (aux_lem_30007 l), finsetDef_401, eq_of_submodule_zmod_lem_6 (S := hyp {l} _) (d := 0) ⟨by simp, by simp⟩,
    aux_eq_lem_12077 (Z' := fun _ => ()) (fun _ _ _ => rfl) fun _ _ _ => rfl, aux_eq_zero_lem_579, aux_sym_3680]
  rintro d ⟨sub, ker⟩
  rw [Finsupp.support_subset_singleton.1 sub, show d l = 0 from ker, Finsupp.single_zero]
  exact Submodule.zero_mem _
theorem aux_eq_lem_14731 (l : ℕ) : aux_sym_9505 W (aux_sym_198 p ι (e p l)) = aux_sym_9505 W (aux_sym_9859 (aux_decl_51 p ι {l})) := by
  rw [e, finsupp_eq_lem_8]
  exact aux_eq_lem_12077 (fun _ _ h => (iff_of_finset_lem_39 ι).1 h l (by simp)) fun _ _ h => (iff_of_finset_lem_39 ι).2 (by simpa using h)

def aux_sym_9758 (ι : ℕ ↪ ℕ) : AuxNs6406 p →* auxDef_4947 :=
  (aux_sym_7793 p ι).comp (Subgroup.inclusion (show AuxNs6406 p ≤ AuxNs4788 (ZMod p) from fun _ h => h))
theorem aux_eq_lem_9483 (g : AuxNs6406 p) (d : auxDef_270 p) : aux_decl_574 (aux_sym_9758 ι g) (aux_sym_198 p ι d) = aux_sym_198 p ι (g.1 d) :=
  eq_of_zmod_lem_98 ι aux_le_lem_115 ⟨g.1, g.2⟩ d
def aux_sym_47 (W : zmodPrimeDef_17 p) (ι : ℕ ↪ ℕ) : AuxStruct247 (AuxNs6406 p) W.M where
  hom := (W.act.aux_sym_254 (aux_sym_9758 ι)).hom
  one := (W.act.aux_sym_254 (aux_sym_9758 ι)).one
  mul := (W.act.aux_sym_254 (aux_sym_9758 ι)).mul
  aux_sym_6360 g := W.fld_1840 (aux_sym_9758 ι g)
theorem aux_eq_lem_13981 (g : AuxNs6406 p) (y : W.M.F) : (aux_sym_47 W ι).aux_sym_4638 g y = aux_sym_9758 ι g • y := rfl

theorem of_zmod_lem_157 {g : AuxNs4788 (ZMod p)} {n : ℕ} (hg : AuxNs4788.AuxStruct101 g n) {d : auxDef_270 p} (hd : aux_sym_5910 p n d) : aux_sym_5910 p n (g.1 d) := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finsupp.support_sum.trans (Finset.biUnion_subset.2 fun l hl => ?_)
  rw [← Finsupp.smul_single_one, g.1.map_smul]
  exact Finsupp.support_smul.trans (hg.2 l (Finset.mem_range.1 (hd hl)))

theorem aux_eq_lem_7279 [W.IsDense] (g : AuxNs6406 p) {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) :
    aux_sym_9758 ι g • finsetDef_189 W ι φ = finsetDef_189 W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  obtain ⟨n, hn, hg, hg'⟩ := ((eventually_filter_lem hφ).and
    ((AuxNs4788.eventually_filter_lem_39 ⟨g.1, g.2⟩).and (AuxNs4788.eventually_filter_lem_39 ⟨g⁻¹.1, g⁻¹.2⟩))).exists
  have hn' : AuxNs381 (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := finset_finsupp_iff_lem.2 fun l hl =>
    (congrArg φ (hg'.1 l hl)).trans (finset_finsupp_iff_lem.1 hn l hl)
  rw [eq_of_finset_lem_116 hn, eq_of_finset_lem_116 hn', eq_of_finset_lem_301, finsetDef_401,
    eq_of_finset_lem_134 (g := aux_sym_9758 ι g) (I := aux_decl_51 p ι (Finset.range n)) (of_zmod_lem_116 ι aux_le_lem_115 hg)]
  have val : ∀ ω d, aux_decl_574 (aux_sym_9758 ι g) (aux_sym_4531 ι (hyp (Finset.range n) φ)) ω d = aux_sym_198 p ι (g.1 d) ω :=
    fun ω d => congrFun (aux_eq_lem_9483 g d.1) ω
  refine congrArg (· ⊞₂ _) (aux_eq_lem_12077 (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, of_zmod_lem_157 hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, of_zmod_lem_157 hg' d.2.1, d.2.2⟩
    rwa [val, val, g.1.apply_symm_apply] at this

theorem eq_of_zmod_lem_156 {c : ZMod p} (hc : c ≠ 0) (φ : AuxNs781 p) : finsetDef_189 W ι (c • φ) = finsetDef_189 W ι φ := by
  have aux_sym_7862 : ∀ s, AuxNs381 s (c • φ) ↔ AuxNs381 s φ := fun s => by simp [AuxNs381, hc]
  have ker : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by simp [hyp, hc]
  simp only [finsetDef_189, aux_sym_7862]
  rw [finsetDef_401, ker, finsetDef_401]

theorem aux_lem_22160 {d : auxDef_270 p} (hd : d ≠ 0) : AuxNs2909 (aux_sym_198 p ι d) :=
  (aux_iff_lem_1763.1 (of_lin_indep_zmod_lem_2 ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()
theorem aux_lem_10183 {d d' : auxDef_270 p} (h : LinearIndependent (ZMod p) ![d, d']) :
    AuxNs2909 (aux_sym_352 (aux_sym_198 p ι d) (aux_sym_198 p ι d')) :=
  (of_lin_indep_zmod_lem_2 ι _ h).comp (aux_lem_18682 (finTwoArrowEquiv _))
theorem lin_indep_zmod_lem_2 : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
theorem aux_sym_1269 {c : ZMod p} (hc : c ≠ 0) (E : aux_sym_1797 → ZMod p) : aux_sym_9505 W (fun ω => c * E ω) = aux_sym_9505 W E :=
  aux_eq_lem_12077 (fun _ _ h => congrArg (c * ·) h) fun _ _ h => mul_left_cancel₀ hc h
theorem of_lin_indep_zmod_lem {d d' : auxDef_270 p} (h : LinearIndependent (ZMod p) ![d, d']) :
    aux_sym_9505 W (aux_sym_198 p ι (d + d')) ⊞₂ aux_sym_9505 W (aux_sym_198 p ι d') = aux_sym_9505 W (aux_sym_198 p ι d) ⊞₂ aux_sym_9505 W (aux_sym_198 p ι d') := by
  rw [aux_lem_32335]
  exact aux_lem_10197 _ _ (aux_lem_10183 h)

variable [W.IsDense]
theorem eq_of_zmod_lem_267 {φ : AuxNs781 p} (hφ : AuxNs381 {0, 1} φ) {d : auxDef_270 p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 → ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    finsetDef_189 W ι φ = aux_sym_9505 W (aux_sym_198 p ι d) ⊞₂ finsetDef_215 W (aux_decl_51 p ι {0, 1}) := by
  rw [eq_of_finset_lem_116 hφ, finsetDef_401, eq_of_submodule_zmod_lem_6 hd]
  rintro d' ⟨sub, ker⟩
  have aux_sym_3472 : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
    ext l
    by_cases h₀ : l = 0
    · simp [e, h₀]
    by_cases h₁ : l = 1
    · simp [e, h₁]
    simpa [e, h₀, h₁, Finsupp.single_apply, Ne.symm h₀, Ne.symm h₁] using
      Finsupp.notMem_support_iff.1 fun h => by simpa [h₀, h₁] using sub h
  rw [aux_sym_3472] at ker ⊢
  exact Submodule.mem_span_singleton.2 (span _ _ ker)

theorem aux_lem_4501 : finsetDef_189 W ι (finsuppDef_53 p 0 + finsuppDef_53 p 1) ⊞₂ finsetDef_189 W ι (finsuppDef_53 p 1) =
    finsetDef_189 W ι (finsuppDef_53 p 0) ⊞₂ finsetDef_189 W ι (finsuppDef_53 p 1) := by
  have s₀ : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₁ : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₂ : (-e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (by rwa [Finsupp.support_neg]) s₀)
  have w₀ : AuxNs381 {0, 1} (finsuppDef_53 p 0) := (aux_lem_30007 0).mono (by simp)
  have w₁ : AuxNs381 {0, 1} (finsuppDef_53 p 1) := (aux_lem_30007 1).mono (by simp)
  have w₂ : AuxNs381 {0, 1} (finsuppDef_53 p 0 + finsuppDef_53 p 1) := fun l hl => by
    rw [LinearMap.add_apply, w₀ l hl, w₁ l hl, add_zero]
  have aux_sym_2786 := of_finset_lem_244 (W := W) (aux_decl_51 p ι {0, 1})
  have aux_sym_1109 := (aux_sym_7494 _ _).trans aux_sym_2786
  have par : ∀ {d : auxDef_270 p}, d.support ⊆ {0, 1} → aux_sym_10020.aux_sym_5591 _ _ (aux_sym_9505 W (aux_sym_198 p ι d)) := fun hd =>
    aux_sym_5591.symm ((aux_sym_2786.aux_sym_6701 _).1 (of_finset_lem_204 hd).aux_sym_10934)
  have aux_sym_10228 : ∀ {d d' : auxDef_270 p}, d.support ⊆ {0, 1} → d'.support ⊆ {0, 1} →
      (aux_sym_9505 W (aux_sym_198 p ι d) ⊞₂ finsetDef_215 W (aux_decl_51 p ι {0, 1})) ⊞₂ (aux_sym_9505 W (aux_sym_198 p ι d') ⊞₂ finsetDef_215 W (aux_decl_51 p ι {0, 1})) =
      aux_sym_9505 W (aux_sym_198 p ι d) ⊞₂ aux_sym_9505 W (aux_sym_198 p ι d') ⊞₂ finsetDef_215 W (aux_decl_51 p ι {0, 1}) ⊞₂ finsetDef_215 W (aux_decl_51 p ι {0, 1}) :=
    fun hd hd' => by
      rw [← aux_sym_5591.aux_lem_58 aux_sym_1109 (aux_sym_5591.box aux_sym_1109 (par hd) (aux_lem_7677 aux_sym_1109)) (par hd'), aux_sym_7494 _ (aux_sym_9505 W _),
        ← aux_sym_5591.aux_lem_58 aux_sym_1109 (par hd') (par hd), aux_sym_7494 (aux_sym_9505 W _) (aux_sym_9505 W _)]
  have indep : LinearIndependent (ZMod p) ![-e p 1, e p 0] := LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 0)
  rw [eq_of_zmod_lem_267 w₂ ⟨s₂, by simp [e, finsuppDef_53]⟩, eq_of_zmod_lem_267 w₁ ⟨s₀, by simp [e, finsuppDef_53]⟩,
    eq_of_zmod_lem_267 w₀ ⟨s₁, by simp [e, finsuppDef_53]⟩, aux_sym_10228 s₂ s₀, aux_sym_10228 s₁ s₀, of_lin_indep_zmod_lem indep, ← neg_one_smul (ZMod p) (e p 1),
    aux_eq_lem_4425, aux_sym_1269 (by simp)]
  · exact fun a b h => ⟨b, by simp [show a = 0 by simpa [e, finsuppDef_53] using h]⟩
  · exact fun a b h => ⟨a, by simp [show b = 0 by simpa [e, finsuppDef_53] using h]⟩
  · exact fun a b h => ⟨a, by
      rw [eq_neg_of_add_eq_zero_right (show a + b = 0 by simpa [e, finsuppDef_53] using h)]
      module⟩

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

end aux_sym_4249.aux_sym_1256
