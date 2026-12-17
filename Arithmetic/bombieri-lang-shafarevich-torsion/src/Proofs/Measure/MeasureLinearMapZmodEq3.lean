module

public import Proofs.Measure.MeasureSubmoduleLinIndep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
namespace aux_sym_2444
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {ι ι' : ℕ ↪ ℕ}

theorem sum_eq_lem_292 {n : ℕ} {d : auxDef_270 p} (hd : aux_sym_5910 p n d) :
    aux_sym_198 p ι d = fun ω => ∑ α : Fin n, d α * aux_sym_271 p (ι α) ω := funext fun ω => by
  rw [aux_sym_198, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range]
theorem eventually_filter_lem_22 (d : auxDef_270 p) : ∀ᶠ n in atTop, aux_sym_5910 p n d :=
  (eventually_gt_atTop (d.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)
omit [Fact p.Prime] in
theorem of_finset_lem_251 {s : Finset ℕ} {I : Finset aux_sym_247} (h : ∀ l ∈ s, aux_sym_225 p (ι l) ∉ I) :
    Disjoint (aux_decl_51 p ι s) I := Finset.disjoint_left.2 (Finset.forall_mem_image.2 h)
omit [Fact p.Prime] in
theorem eventually_lem_23 (ι : ℕ ↪ ℕ) (I : Finset aux_sym_247) : ∀ᶠ l in atTop, aux_sym_225 p (ι l) ∉ I := by
  have inj : Function.Injective fun l => aux_sym_225 p (ι l) := fun _ _ h => ι.injective (congrArg Prod.snd h)
  exact Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite.eventually I.eventually_cofinite_notMem

theorem aux_lem_12999 (ι : ℕ ↪ ℕ) {n : ℕ} {B : aux_sym_788} {E : Fin n → aux_sym_1797 → ZMod p} (hE : AuxNs2909 fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ g : auxDef_4947,
      (∀ d, aux_sym_5910 p n d → aux_decl_574 g (aux_sym_198 p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • finsetDef_215 W (aux_decl_51 p ι (Finset.range n)) = B.aux_sym_191 W := by
  obtain ⟨g, hg, aux_sym_5928⟩ := aux_sym_788.aux_lem_4483 aux_le_lem_115 hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · simp only [sum_eq_lem_292 hd, ← hg]
    rfl
  · rw [← aux_sym_788.aux_eq_lem_13221 aux_sym_5928, aux_sym_788.aux_sym_191]
    congr 2
    ext m
    simp [aux_decl_51, Fin.exists_iff]

theorem aux_eq_lem_12156 {d : auxDef_270 p} (hd : d ≠ 0) : ∃ g : AuxNs6406 p, g.1 (e p 0) = d := by
  obtain ⟨φ, fin, h₁, h₂⟩ : ∃ φ : AuxNs781 p, (∀ᶠ n in atTop, φ (e p n) = 0) ∧ φ (e p 0) = 1 ∧ φ d ≠ 0 := by
    by_cases h : d 0 = 0
    · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
      have : l ≠ 0 := fun e => hl (e ▸ h)
      refine ⟨finsuppDef_53 p 0 + finsuppDef_53 p l, (eventually_gt_atTop l).mono fun n hn => ?_, by simp [e, finsuppDef_53, this],
        by simpa [finsuppDef_53, h] using hl⟩
      simp [e, finsuppDef_53, hn.ne, hn.ne_zero.symm]
    · exact ⟨finsuppDef_53 p 0, (eventually_gt_atTop 0).mono fun n hn => by simp [e, finsuppDef_53, hn.ne], by simp [e, finsuppDef_53], h⟩
  let f : auxDef_270 p →ₗ[ZMod p] auxDef_270 p := LinearMap.id + φ.smulRight (d - e p 0)
  let f' : auxDef_270 p →ₗ[ZMod p] auxDef_270 p := LinearMap.id - φ.smulRight ((φ d)⁻¹ • (d - e p 0))
  have inv : f ∘ₗ f' = LinearMap.id ∧ f' ∘ₗ f = LinearMap.id := by
    constructor <;>
    · refine LinearMap.ext fun x => ?_
      simp only [f, f', LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_sub, LinearMap.map_smul, h₁]
      match_scalars <;> field_simp <;> ring
  refine ⟨⟨LinearEquiv.ofLinearMap f f' inv.1 inv.2, fin.mono fun n hn => ?_⟩, ?_⟩
  · exact show f (e p n) = e p n by simp [f, hn]
  · exact show f (e p 0) = d by simp [f, h₁]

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
theorem aux_eq_lem_14770 {d : auxDef_270 p} (hd : d ≠ 0) : (aux_sym_8417 W ι).F 1 d = aux_sym_9505 W (aux_sym_198 p ι d) := (aux_sym_8417 W ι).aux_eq_lem_782 hd
theorem eq_of_finset_lem_266 {φ : AuxNs781 p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : AuxNs381 s φ) :
    (aux_sym_8417 W ι).H 1 φ = finsetDef_401 W ι s φ := ((aux_sym_8417 W ι).aux_lem_632 (hs.of_finset_lem_238 h₀)).trans (eq_of_finset_lem_116 hs)

variable {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ)
include hγ
theorem aux_eq_lem_16283 (g : AuxNs6406 p) {d : auxDef_270 p} (hd : d ≠ 0) : aux_sym_9758 ι g • (aux_sym_8417 W ι).F γ d = (aux_sym_8417 W ι).F γ (g.1 d) := by
  rw [AuxNs857.F, AuxNs857.F, dite_eq_left hγ, dite_eq_left hγ]
  exact ((aux_sym_8417 W ι).B.aux_sym_8338 ⟨γ, hγ⟩).fld_196 g d hd

theorem aux_lem_24014 {d₀ : auxDef_270 p} (h₀ : d₀ ≠ 0) : aux_sym_34 (aux_sym_198 p ι d₀) ((aux_sym_8417 W ι).F γ d₀) := fun g hg => by
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, aux_sym_3399⟩ :=
    ((eventually_filter_lem_22 d₀).and (eventually_forall_ge_atTop.2 (eventually_lem_23 (p := p) ι I))).exists
  refine (aux_sym_8417 W ι).mem_of_zmod_lem_4 (aux_eq_lem_12582 {g}) i d₀ h₀ hi (fun c d hd hl => ?_) (fun φ hφ h_step_5317 => ?_) hγ g rfl
  · rintro g rfl
    have ne : c • d₀ + d ≠ 0 := fun h => by
      obtain ⟨l, mem⟩ := Finsupp.support_nonempty_iff.2 hd
      have zero : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h => (Finset.mem_range.1 (hi h)).not_ge (hl l mem)
      exact Finsupp.mem_support_iff.1 mem (by simpa [zero] using DFunLike.congr_fun h l)
    have fix : aux_decl_574 g (aux_sym_198 p ι d) = aux_sym_198 p ι d :=
      Renaming.eq_of_finset_lem_117 hI (of_finset_lem_251 fun l mem => aux_sym_3399 l (hl l mem)).symm (of_finset_lem_188 subset_rfl)
    rw [aux_eq_lem_14770 ne]
    refine aux_sym_9660 (aux_lem_4491 _) g (funext fun ω => ?_)
    simp only [aux_lem_32335, aux_eq_lem_4425]
    exact congrArg₂ (c * · + ·) (congrFun hg ω) (congrFun fix ω)
  · rintro g rfl
    obtain ⟨n, hn⟩ := (eventually_filter_lem hφ).exists
    have aux_sym_7862 : AuxNs381 (Finset.Ico i n) φ := fun l hl =>
      (lt_or_ge l i).elim (h_step_5317 l) fun h => hn l (by simpa [h] using hl)
    rw [eq_of_finset_lem_266 hφ.1 aux_sym_7862]
    exact of_finset_lem_371 _ φ g I hI (of_finset_lem_251 fun l hl => aux_sym_3399 l (Finset.mem_Ico.1 hl).1)

omit hγ in
theorem tendsto_nhds_lem_6 (W : zmodPrimeDef_17 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → auxDef_4947,
    (∀ d, ∀ᶠ n in atTop, aux_decl_574 (g n) (aux_sym_198 p ι d) = aux_sym_198 p ι' d) ∧ ∀ γ, aux_sym_5666 p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (aux_sym_8417 W ι).F γ d) atTop (𝓝 ((aux_sym_8417 W ι').F γ d)) := by
  choose g hg neg using fun n =>
    aux_lem_12999 (W := W) ι (aux_lem_25377 aux_le_lem_115 (Fin.valEmbedding.trans ι')) (aux_lem_7689 ι' (aux_le_lem_115 (p := p)) n)
  have carry : ∀ n d, aux_sym_5910 p n d → aux_decl_574 (g n) (aux_sym_198 p ι d) = aux_sym_198 p ι' d := fun n d hd =>
    (hg n d hd).trans (sum_eq_lem_292 hd).symm
  refine ⟨g, fun d => (eventually_filter_lem_22 d).mono fun n => carry n d, fun γ hγ => ?_⟩
  refine ((aux_sym_8417 W ι).aux_lem_5763 (aux_sym_8417 W ι') (tendsto_nhds_lem_145 g) 1 0 (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1
  · have h₀ : d ≠ 0 := fun h => hd (by simp [h, aux_sym_5910])
    refine tendsto_const_nhds.congr' ((eventually_filter_lem_22 d).mono fun n hn => ?_)
    exact (aux_eq_lem_14770 h₀).trans (by simp only [aux_eq_lem_14770 h₀, aux_sym_7913 _ (aux_lem_4491 d), carry n d hn])
  · refine tendsto_const_nhds.congr' ((eventually_filter_lem hφ).mono fun n hn => ?_)
    refine (eq_of_finset_lem_266 hφ.1 hn).trans ?_
    have : aux_decl_574 (g n) (aux_sym_4531 ι (hyp (Finset.range n) φ)) = aux_sym_4531 ι' (hyp (Finset.range n) φ) :=
      funext fun ω => funext fun d => congrFun (carry n d.1 d.2.1) ω
    simp only [eq_of_finset_lem_266 hφ.1 hn, eq_of_finset_lem_301, this, neg]
    exact congrArg (_ ⊞₂ ·) (one_smul _ _).symm

omit hγ in
theorem aux_eq_lem_6653 (W : zmodPrimeDef_17 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (aux_sym_8417 W ι).m = (aux_sym_8417 W ι').m := by
  obtain ⟨g, -, lim⟩ := tendsto_nhds_lem_6 W ι ι'
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine Measure.ext fun I hI => ?_
  have aux_sym_8338 := (aux_lem_24873 (p := p)).aux_decl_155 hI
  have aux_sym_1626 := (continuous_lem_125.tendsto _).comp ((lim _ aux_sym_8338 _ h₀).prodMk_nhds (lim 1 aux_lem_24873 _ h₀))
  have mass : ∀ ι, aux_sym_6129 ((aux_sym_8417 W ι).F (I.indicator 1) (e p 0)) ((aux_sym_8417 W ι).F 1 (e p 0)) = (aux_sym_8417 W ι).m.real I :=
    fun ι => by
      rw [AuxNs857.aux_eq_lem_7142 _ aux_sym_8338 aux_lem_24873 h₀, ← integral_indicator_one hI]
      refine integral_congr_ae (.of_forall fun μ => ?_)
      by_cases h : μ ∈ I <;> simp [h]
  simp only [Function.comp_def, aux_sym_5245, mass] at aux_sym_1626
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1
    (tendsto_nhds_unique tendsto_const_nhds aux_sym_1626)

theorem aux_eq_lem_4180 (ι ι' : ℕ ↪ ℕ) {d : auxDef_270 p} (hd : d ≠ 0) :
    (aux_sym_8417 W ι').F γ d = auxDef_13770 (aux_sym_198 p ι (e p 0)) ((aux_sym_8417 W ι).F γ (e p 0)) (aux_sym_198 p ι' d) := by
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have fix := aux_lem_24014 (W := W) (ι := ι) hγ h₀
  obtain ⟨h, rfl⟩ := aux_eq_lem_12156 hd
  obtain ⟨g, carry, lim⟩ := tendsto_nhds_lem_6 W ι ι'
  rw [← aux_eq_lem_16283 hγ h h₀, ← aux_eq_lem_9483, ← (aux_eq_lem_10563 (aux_lem_22160 h₀) fix).1 _ _ (aux_lem_22160 h₀)]
  refine congrArg _ (tendsto_nhds_unique (lim γ hγ _ h₀) (tendsto_const_nhds.congr' ?_))
  filter_upwards [carry (e p 0)] with n hn
  rw [← hn, aux_eq_lem_8032 fix]
end aux_sym_2444

end aux_sym_4249.aux_sym_1256
