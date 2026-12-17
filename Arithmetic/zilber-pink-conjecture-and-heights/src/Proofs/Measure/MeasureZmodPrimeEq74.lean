module
public import Proofs.Measure.MeasureSubmoduleLinIndep7

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857
export _root_.aux_sym_4249.aux_sym_1256.AuxNs857 (aux_eq_lem_782 aux_lem_632 mem_of_zmod_lem_4 aux_eq_lem_7142 aux_eq_lem_11068 nnrealFinsetFinsuppDef)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (aux_lem_4483)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6406
export _root_.aux_sym_4249.aux_sym_1256.AuxNs6406 (aux_lem_30523)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6406
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_ne_zero_lem_5 aux_lem_29367 aux_lem_29244 aux_sym_5245 eq_of_finset_lem_348 auxDef_13770)
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_8032 aux_lem_25377 zmodDef_275 ne_zero_of_zmod_lem_21)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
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
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {ι ι' : ℕ ↪ ℕ}

theorem sum_eq_lem_292 {n : ℕ} {d : auxDef_270 p} (hd : aux_sym_5910 p n d) :
    aux_sym_198 p ι d = fun ω => ∑ α : Fin n, d α * aux_sym_271 p (ι α) ω := by
  funext ω
  exact (Finsupp.sum_of_support_subset d hd _ (by simp)).trans (Finset.sum_range _)
theorem eventually_filter_lem_22 (d : auxDef_270 p) : ∀ᶠ n in atTop, aux_sym_5910 p n d :=
  ((eventually_all_finset _).2 fun l _ => eventually_gt_atTop l).mono fun _ h l hl =>
    Finset.mem_range.2 (h l hl)
omit [Fact p.Prime] in
theorem of_finset_lem_251 {s : Finset ℕ} {I : Finset aux_sym_247} (h : ∀ l ∈ s, aux_sym_225 p (ι l) ∉ I) :
    Disjoint (aux_decl_51 p ι s) I :=
  by simpa [aux_decl_51, Finset.disjoint_left] using h
omit [Fact p.Prime] in
theorem eventually_lem_23 (ι : ℕ ↪ ℕ) (I : Finset aux_sym_247) : ∀ᶠ l in atTop, aux_sym_225 p (ι l) ∉ I := by
  rw [← Nat.cofinite_eq_atTop]
  exact Tendsto.eventually (f := fun l => aux_sym_225 p (ι l)) (Function.Injective.tendsto_cofinite
    ((Prod.mk_right_injective _).comp ι.injective)) I.eventually_cofinite_notMem
theorem aux_lem_12999 (ι : ℕ ↪ ℕ) {n : ℕ} {B : aux_sym_788} {E : Fin n → aux_sym_1797 → ZMod p}
    (hE : AuxNs2909 fun ω α => E α ω) (hB : B.Is fun ω α => E α ω) : ∃ g : auxDef_4947,
      (∀ d, aux_sym_5910 p n d → aux_decl_574 g (aux_sym_198 p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • finsetDef_215 W (aux_decl_51 p ι (Finset.range n)) = B.aux_sym_191 W := by
  obtain ⟨g, hg, aux_sym_5928⟩ := aux_sym_788.aux_lem_4483 aux_le_lem_115 hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · rw [sum_eq_lem_292 hd]
    funext ω
    exact Finset.sum_congr rfl fun α _ => congrArg (d α * ·) (congrFun (hg α) ω)
  · have : aux_decl_51 p ι (Finset.range n) =
        Finset.univ.image fun α : Fin n => aux_sym_225 p (Fin.valEmbedding.trans ι α) := by
      ext; simp [aux_decl_51, Fin.exists_iff]
    rw [this]
    exact aux_sym_788.aux_eq_lem_13221 aux_sym_5928
theorem aux_eq_lem_12156 {d : auxDef_270 p} (hd : d ≠ 0) : ∃ g : AuxNs6406 p, g.1 (e p 0) = d := by
  obtain ⟨φ, hφ, h⟩ := aux_lem_29244 ![d] (linearIndependent_unique_iff.2 hd)
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![d] φ hφ h
  exact ⟨g, by simpa using (hg 0).1⟩
theorem aux_lem_24873 : aux_sym_5666 p 1 := aux_sym_5666.const 1
variable [W.IsDense]
def aux_sym_8417 (W : zmodPrimeDef_17 p) [W.IsDense] (ι : ℕ ↪ ℕ) : AuxNs857 p W.M where
  M₀ := W.M
  mass := W.mass
  a := aux_sym_47 W ι
  X := aux_sym_7810 W ι
  B := (aux_lem_29367 W.mass (aux_sym_7810 W ι)).some
  φ := AuxStruct26.Hom.aux_decl_6 _
  aux_sym_6360 _ _ _ := rfl
theorem aux_eq_lem_14770 {d : auxDef_270 p} (hd : d ≠ 0) : (aux_sym_8417 W ι).F 1 d = aux_sym_9505 W (aux_sym_198 p ι d) :=
  AuxNs857.aux_eq_lem_782 _ hd
theorem eq_of_finset_lem_266 {φ : AuxNs781 p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : AuxNs381 s φ) :
    (aux_sym_8417 W ι).H 1 φ = finsetDef_401 W ι s φ :=
  (AuxNs857.aux_lem_632 _ (hs.of_finset_lem_238 h₀)).trans (eq_of_finset_lem_116 hs)
variable {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ)
include hγ
theorem aux_eq_lem_16283 (g : AuxNs6406 p) {d : auxDef_270 p} (hd : d ≠ 0) :
    aux_sym_9758 ι g • (aux_sym_8417 W ι).F γ d = (aux_sym_8417 W ι).F γ (g.1 d) := by
  unfold AuxNs857.F
  rw [dif_pos hγ, dif_pos hγ]
  exact ((aux_sym_8417 W ι).B.aux_sym_8338 ⟨γ, hγ⟩).fld_196 g d hd
theorem aux_lem_24014 {d₀ : auxDef_270 p} (h₀ : d₀ ≠ 0) : aux_sym_34 (aux_sym_198 p ι d₀) ((aux_sym_8417 W ι).F γ d₀) := by
  intro g hg
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, aux_sym_3399⟩ :=
    ((eventually_filter_lem_22 d₀).and (eventually_forall_ge_atTop.2 (eventually_lem_23 ι I))).exists
  refine AuxNs857.mem_of_zmod_lem_4 _ (aux_eq_lem_12582 {g}) i d₀ h₀ hi (fun c d hd hd' => ?_)
    (fun φ hφ h_step_5317 => ?_) hγ g (Set.mem_singleton g)
  · have ne : c • d₀ + d ≠ 0 := by
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
      have h0 : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h =>
        (Finset.mem_range.1 (hi h)).not_ge (hd' l hl)
      intro h
      exact Finsupp.mem_support_iff.1 hl (by simpa [h0] using DFunLike.congr_fun h l)
    rintro g rfl
    rw [aux_eq_lem_14770 ne, aux_sym_7913 _ (aux_lem_4491 _)]
    have h_step_12493 : ∀ ω, aux_sym_198 p ι d (g.1.symm ω) = aux_sym_198 p ι d ω := fun ω =>
      aux_eq_lem_4840 fun l hl => aux_iff_lem_1797.2 (congrFun (hI.aux_decl_130.1 ω) ⟨_, aux_sym_3399 l (hd' l hl)⟩)
    refine congrArg (aux_sym_9505 W) (funext fun ω => ?_)
    have h₁ := congrFun hg ω
    simp only [aux_decl_574, Function.comp_apply, aux_lem_32335, aux_eq_lem_4425] at h₁ ⊢
    rw [h₁, h_step_12493]
  · obtain ⟨n, hn⟩ := (eventually_filter_lem hφ).exists
    have hs : AuxNs381 (Finset.Ico i n) φ := fun l hl => (lt_or_ge l i).elim (h_step_5317 l) fun h =>
      hn l fun h' => hl (Finset.mem_Ico.2 ⟨h, Finset.mem_range.1 h'⟩)
    rintro g rfl
    rw [eq_of_finset_lem_266 hφ.1 hs]
    exact of_finset_lem_371 _ φ g I hI
      (of_finset_lem_251 fun l hl => aux_sym_3399 l (Finset.mem_Ico.1 hl).1)
omit hγ in
theorem tendsto_nhds_lem_6 (W : zmodPrimeDef_17 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → auxDef_4947,
    (∀ d, ∀ᶠ n in atTop, aux_decl_574 (g n) (aux_sym_198 p ι d) = aux_sym_198 p ι' d) ∧ ∀ γ, aux_sym_5666 p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (aux_sym_8417 W ι).F γ d) atTop (𝓝 ((aux_sym_8417 W ι').F γ d)) := by
  have hB : ∀ n, (aux_sym_788.aux_decl_51 (aux_decl_51 p ι' (Finset.range n))).Is
      fun ω (α : Fin n) => aux_sym_271 p (ι' α) ω := fun n => by
      show Setoid.ker _ = aux_sym_3124 (aux_decl_51 p ι' (Finset.range n))
      rw [← eq_of_finset_lem_348]
      refine Setoid.ext fun ω ω' => ?_
      rw [Setoid.ker_def, Setoid.ker_def, iff_of_finset_lem_39, funext_iff]
      simp [Fin.forall_iff]
  choose g hg hneg using fun n => aux_lem_12999 (W := W) (E := fun α ω => aux_sym_271 p (ι' α) ω) ι
    (aux_lem_25377 aux_le_lem_115 (Fin.valEmbedding.trans ι')) (hB n)
  have lim : ∀ d, ∀ᶠ n in atTop, aux_decl_574 (g n) (aux_sym_198 p ι d) = aux_sym_198 p ι' d := fun d =>
    (eventually_filter_lem_22 d).mono fun n hn => (hg n d hn).trans (sum_eq_lem_292 hn).symm
  refine ⟨g, lim, fun γ hγ d hd => ((aux_sym_8417 W ι).aux_lem_5763 (aux_sym_8417 W ι') (tendsto_nhds_lem_145 g) 1 0
    (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1 d hd⟩
  · have hd : d ≠ 0 := fun h => hd (by simp [aux_sym_5910, h])
    show Tendsto (fun n => g n • (aux_sym_8417 W ι).F 1 d) atTop (𝓝 ((aux_sym_8417 W ι').F 1 d))
    rw [aux_eq_lem_14770 hd, aux_eq_lem_14770 hd]
    refine tendsto_const_nhds.congr' ((lim d).mono fun n hn => ?_)
    beta_reduce
    rw [aux_sym_7913 _ (aux_lem_4491 d), hn]
  · show Tendsto (fun n => g n • (aux_sym_8417 W ι).H 1 φ) atTop (𝓝 ((aux_sym_8417 W ι').H 1 φ))
    refine tendsto_const_nhds.congr' ((eventually_filter_lem hφ).mono fun n hn => ?_)
    beta_reduce
    rw [eq_of_finset_lem_266 hφ.1 hn, eq_of_finset_lem_266 hφ.1 hn, eq_of_finset_lem_301, (hneg n).trans (one_smul _ _), finsetDef_401]
    congr 2
    funext ω d
    exact (congrFun ((hg n d.1 d.2.1).trans (sum_eq_lem_292 d.2.1).symm) ω).symm
omit hγ in
theorem aux_eq_lem_6653 (W : zmodPrimeDef_17 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (aux_sym_8417 W ι).m = (aux_sym_8417 W ι').m := by
  obtain ⟨g, hg, -⟩ := tendsto_nhds_lem_6 W ι ι'
  obtain ⟨n, hn, h₀⟩ := ((eventually_all.2 fun v => hg (zmodDef_275 v)).and (hg (e p 0))).exists
  have move : ∀ x, x ≠ 0 → aux_decl_574 (g n) (aux_sym_198 p ι x) = aux_sym_198 p ι' x →
      (aux_sym_8417 W ι').F 1 x = g n • (aux_sym_8417 W ι).F 1 x := fun x h0 hx => by
    rw [aux_eq_lem_14770 h0, aux_eq_lem_14770 h0, aux_sym_7913 _ (aux_lem_4491 x), hx]
  have line : ∀ v, zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = zmodDef_275 v := fun v => by
    induction v using OnePoint.rec <;> rfl
  refine AuxNs857.aux_eq_lem_11068 _ _ ?_ fun l => le_of_eq ?_
  · have h := (aux_sym_8417 W ι').aux_eq_lem_7142 aux_lem_24873 aux_lem_24873 (aux_ne_zero_lem_5 0)
    rw [move _ (aux_ne_zero_lem_5 0) h₀, aux_sym_5245, AuxNs857.aux_eq_lem_7142 _ aux_lem_24873 aux_lem_24873 (aux_ne_zero_lem_5 0)] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (by simpa [Measure.real] using h)
  · simp only [AuxNs857.nnrealFinsetFinsuppDef, line, aux_sym_2804]
    rw [← _root_.dist_smul (g n) _ 0, aux_sym_9332, eq_of_zmod_lem_330]
    simp only [move _ (ne_zero_of_zmod_lem_21 _) (hn _), smul_comm (g n) l]
theorem aux_eq_lem_4180 (ι ι' : ℕ ↪ ℕ) {d : auxDef_270 p} (hd : d ≠ 0) :
    (aux_sym_8417 W ι').F γ d = auxDef_13770 (aux_sym_198 p ι (e p 0)) ((aux_sym_8417 W ι).F γ (e p 0)) (aux_sym_198 p ι' d) := by
  obtain ⟨h, rfl⟩ := aux_eq_lem_12156 hd
  obtain ⟨g, hg, lim⟩ := tendsto_nhds_lem_6 W ι ι'
  have fix := aux_lem_24014 (W := W) (ι := ι) hγ (aux_ne_zero_lem_5 0)
  obtain ⟨n, hn⟩ := (hg (e p 0)).exists
  have eq : (aux_sym_8417 W ι').F γ (e p 0) = g n • (aux_sym_8417 W ι).F γ (e p 0) := by
    refine tendsto_nhds_unique (lim γ hγ _ (aux_ne_zero_lem_5 0)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hg (e p 0)] with m hm
    rw [← aux_eq_lem_8032 fix, ← aux_eq_lem_8032 fix, hm, hn]
  rw [← aux_eq_lem_9483 h (e p 0), ← hn, ← aux_eq_lem_16283 hγ h (aux_ne_zero_lem_5 0), eq, smul_smul]
  exact (aux_eq_lem_8032 fix _).symm
end aux_sym_2444

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
