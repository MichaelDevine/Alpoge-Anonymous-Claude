module

public import Proofs.Measure.MeasurableMeasureIntegrable16

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W)
namespace AuxNs413
variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, aux_sym_5666 p (β α))
  {E : Option σ → aux_sym_1797 → ZMod p} (hE : AuxNs2909 fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def zmodNnrealOptionDef (β : σ → ℝ → ℝ≥0) (E : Option σ → aux_sym_1797 → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  aux_sym_6440.integralDef_10 (D.aux_sym_2265 γ (E none)) (D.aux_sym_2836 β fun α => E (some α)) a

include hβ hE
omit [W.IsDense] in
private theorem aux_lem_16044 : aux_sym_34 (fun ω α => E (some α) ω) (D.aux_sym_2836 β fun α => E (some α)) :=
  D.of_nnreal_lem_146 hβ (hE.aux_sym_89 (Option.some_injective σ))

omit [W.IsDense] in
theorem eq_of_zmod_option_lem (hγ : aux_sym_5666 p γ) {E' : Option σ → aux_sym_1797 → ZMod p} (h_step_42058 : AuxNs2909 fun ω o => E' o ω) :
    D.zmodNnrealOptionDef β E a γ = D.zmodNnrealOptionDef β E' a γ := by
  obtain ⟨g, hg⟩ := hE.aux_lem_28708 h_step_42058
  rw [zmodNnrealOptionDef, ← aux_eq_lem_10591 g, D.eqv γ hγ g _ (hE.aux_sym_62 none), D.eq_of_nnreal_lem_543 g hβ (hE.aux_sym_89 (Option.some_injective σ))]
  simp only [hg, zmodNnrealOptionDef]

private theorem measure_exists_lem (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') :
    ∃ (ν : Measure (Bool ⊕ σ → ℝ)) (_ : IsFiniteMeasure ν) (Φ : aux_sym_6440.Flat (W.M.Sub Unit) ν) (f f' g : _ → ℝ),
      Φ.Rep f (D.aux_sym_2265 γ (E none)) ∧ Φ.Rep f' (D.aux_sym_2265 γ' (E none)) ∧ Φ.Rep g (D.aux_sym_2836 β fun α => E (some α)) := by
  obtain ⟨ν, fin, Φ, rep⟩ := D.aux_lem_3230 hE (J := Bool ⊕ σ) (Sum.elim (fun _ => none) some)
    (Sum.elim (fun b => cond b γ γ') β) (by rintro (⟨_ | _⟩ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, fin, Φ, _, _, _, rep (.inl true), rep (.inl false), sum_mem_of_measurable_measure_lem _ fun α => rep (.inr α)⟩

theorem eq_of_nnreal_lem_274 (hγ : aux_sym_5666 p γ) (c : ℝ≥0) : D.zmodNnrealOptionDef β E a (c • γ) = c ^ 2 * D.zmodNnrealOptionDef β E a γ := by
  obtain ⟨ν, _, Φ, f, -, g, aux_sym_8801, -, aux_sym_5923⟩ := D.measure_exists_lem hβ hE hγ hγ
  rw [zmodNnrealOptionDef, D.smul hγ (hE.aux_sym_62 none), aux_sym_6440.Flat.eq_of_nnreal_lem_544 aux_sym_8801 aux_sym_5923, zmodNnrealOptionDef]

theorem dist_le_lem_157 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') :
    |√(D.zmodNnrealOptionDef β E a γ) - √(D.zmodNnrealOptionDef β E a γ')| ≤ dist (D.aux_sym_2265 γ (E none)) (D.aux_sym_2265 γ' (E none)) := by
  obtain ⟨ν, _, Φ, f, f', g, aux_sym_8801, h_step_22796, aux_sym_5923⟩ := D.measure_exists_lem hβ hE hγ hγ'
  exact aux_sym_6440.Flat.dist_le_lem_13 aux_sym_8801 h_step_22796 aux_sym_5923 a

theorem aux_eq_lem_10238 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.zmodNnrealOptionDef β E a (γ + γ') = D.zmodNnrealOptionDef β E a γ + D.zmodNnrealOptionDef β E a γ' := by
  obtain ⟨ν, _, Φ, f, f', g, aux_sym_8801, h_step_22796, aux_sym_5923⟩ := D.measure_exists_lem hβ hE hγ hγ'
  have aux_sym_5108 := D.aux_lem_16044 hβ hE
  rw [zmodNnrealOptionDef, D.add hγ hγ' (hE.aux_sym_62 none)]
  refine D.aux_eq_lem_1916 hγ (hE.aux_sym_62 none) hE.1 (D.aux_sym_9578 hγ' hE none)
    (aux_sym_5108.mono fun _ _ e => funext fun α => congrFun e (some α)) ?_
    (D.aux_eq_zero_lem_2042 hγ hE (fun α => Option.some_ne_none α) aux_sym_5108) aux_sym_8801 h_step_22796 aux_sym_5923 a
  simp only [D.aux_sym_4277 hγ hγ' (hE.aux_sym_62 none), ← NNReal.coe_mul, h, NNReal.coe_zero, integral_zero]

theorem log_eq_lem_83 : D.zmodNnrealOptionDef β E a 1 = val ((D.aux_sym_2836 β fun α => E (some α)).step a) * Real.log p := by
  rw [zmodNnrealOptionDef, D.one _ (hE.aux_sym_62 none),
    aux_sym_6440.aux_eq_lem_11372 (aux_eq_lem_8116 (hE.aux_lem_20109 fun α => Option.some_ne_none α) (D.aux_lem_16044 hβ hE)),
    aux_eq_lem_12804 (hE.aux_sym_62 none).1, (hE.aux_sym_62 none).H, ZMod.card]

private abbrev optionDef_134 (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem aux_eq_lem_15466 (hγ : aux_sym_5666 p γ) : D.zmodNnrealOptionDef β E a (γ ∘ aux_sym_7321 p √2) = D.zmodNnrealOptionDef β E a γ := by
  have hr : aux_sym_5666 p (γ ∘ aux_sym_7321 p √2) := hγ.aux_sym_7321 (Real.sqrt_pos.2 two_pos)
  obtain ⟨E', h_step_42058⟩ := zmod_exists_of_prime_lem_2 p (Σ o, Fin (optionDef_134 σ o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.aux_decl_196 (optionDef_134 σ) (by rintro (_ | _) <;> simp) hE h_step_42058
  let i : Fin 2 → Option σ → Σ o, Fin (optionDef_134 σ o) := fun l o => o.elim ⟨none, l⟩ fun α => ⟨some α, 0⟩
  have hi : ∀ l, Function.Injective (i l) := fun l =>
    Function.LeftInverse.injective (g := Sigma.fst) (by rintro (_ | _) <;> rfl)
  have aux_sym_4795 := fun l => h_step_42058.aux_sym_89 (hi l)
  set y := D.aux_sym_2836 β fun α => E' ⟨some α, 0⟩ with hy
  have aux_sym_10730 : aux_sym_34 (fun ω α => E' ⟨some α, 0⟩ ω) y := D.aux_lem_16044 hβ (aux_sym_4795 0)
  have transfer : D.zmodNnrealOptionDef β E a γ = aux_sym_6440.integralDef_10 ((NNReal.sqrt 2)⁻¹ • aux_sym_4518 Finset.univ fun l : Fin 2 =>
      D.aux_sym_2265 (γ ∘ aux_sym_7321 p √2) (E' ⟨none, l⟩)) y a := by
    have left : aux_sym_3844.aux_decl_926 φ hφ (aux_sym_4518 Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = D.aux_sym_2836 β fun α => E (some α) := by
      rw [eq_of_finset_lem_145]
      exact congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).1)
    have right : aux_sym_3844.aux_decl_926 ψ hψ (aux_sym_4518 Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
      rw [eq_of_finset_lem_145]
      refine congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).2.trans ?_)
      simpa [aux_sym_4518] using D.aux_eq_lem_16186 (hβ α) (h_step_42058.aux_sym_62 _) (q := 1) (n := 0) rfl
    rw [zmodNnrealOptionDef, ← (hx none ⟨γ, hγ⟩).1, ← left, aux_eq_lem_5439, ← aux_eq_lem_5439 ψ hψ, right, (hx none ⟨γ, hγ⟩).2]
    simp only [Nat.cast_ofNat]
  obtain ⟨ν, _, Φ, rep⟩ := D.aux_lem_3230 h_step_42058 id (fun j => j.1.elim (γ ∘ aux_sym_7321 p √2) β)
    (by rintro ⟨_ | α, l⟩; exacts [hr, hβ α])
  have ry : Φ.Rep _ y := sum_mem_of_measurable_measure_lem _ fun α => rep ⟨some α, 0⟩
  have aux_sym_10513 : ∀ l : Fin 2, Φ.Rep (fun ω => ω ⟨none, l⟩) (D.aux_sym_2265 (γ ∘ aux_sym_7321 p √2) (E' ⟨none, l⟩)) := fun l => rep ⟨none, l⟩
  have r₀ := aux_sym_10513 0
  have r₁ := aux_sym_10513 1
  have aux_sym_9401 := sum_mem_of_measurable_measure_lem Finset.univ aux_sym_10513
  have two : (aux_sym_4518 Finset.univ fun l : Fin 2 => D.aux_sym_2265 (γ ∘ aux_sym_7321 p √2) (E' ⟨none, l⟩)) =
      D.aux_sym_2265 (γ ∘ aux_sym_7321 p √2) (E' ⟨none, 0⟩) ⊞₂ D.aux_sym_2265 (γ ∘ aux_sym_7321 p √2) (E' ⟨none, 1⟩) :=
    aux_sym_6440.Flat.aux_lem_392 (by simpa only [Fin.sum_univ_two] using aux_sym_9401) (Φ.add r₀ r₁)
  have aux_sym_8686 : aux_sym_6129 (D.aux_sym_2265 (γ ∘ aux_sym_7321 p √2) (E' ⟨none, 0⟩)) (D.aux_sym_2265 (γ ∘ aux_sym_7321 p √2) (E' ⟨none, 1⟩)) = 0 :=
    D.aux_eq_zero_lem_2042 hr h_step_42058 (i := fun _ : Unit => ⟨none, 1⟩) (by simp)
      (((D.eqv _ hr).aux_sym_35 (h_step_42058.aux_sym_62 _)).mono fun _ _ e => congrFun e ())
  rw [transfer, two, aux_sym_6440.Flat.eq_of_nnreal_lem_544 (Φ.add r₀ r₁) ry, D.aux_eq_lem_1916 hr (h_step_42058.aux_sym_62 _) h_step_42058.1 (D.aux_sym_9578 hr h_step_42058 _)
    (aux_sym_10730.mono fun _ _ e => funext fun α => congrFun e _) aux_sym_8686 (D.aux_eq_zero_lem_2042 hr h_step_42058 (by simp) aux_sym_10730) r₀ r₁ ry]
  have e₀ := D.eq_of_zmod_option_lem hβ hE a hr (aux_sym_4795 0)
  have e₁ := D.eq_of_zmod_option_lem hβ hE a hr (aux_sym_4795 1)
  change _ = _ * (D.zmodNnrealOptionDef β (fun o => E' (i 0 o)) a _ + D.zmodNnrealOptionDef β (fun o => E' (i 1 o)) a _)
  rw [← e₀, ← e₁, NNReal.coe_inv, inv_pow, ← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_ofNat]
  ring

omit hβ in
private theorem indicator_eq_of_measurable_lem_8 {I : Set ℝ} (hI : MeasurableSet I) :
    aux_sym_2804 (D.aux_sym_2265 (I.indicator 1) (E none)) ^ 2 = D.m.real I := by
  have aux_sym_8338 : aux_sym_5666 p (I.indicator 1) := (aux_sym_5666.const 1).aux_decl_155 hI
  rw [← aux_sym_2604, D.aux_sym_4277 aux_sym_8338 aux_sym_8338 (hE.aux_sym_62 none), ← integral_indicator_one hI]
  congr 1
  ext μ
  by_cases hμ : μ ∈ I <;> simp [hμ]

theorem indicator_eq_of_measurable_lem_3 (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.zmodNnrealOptionDef β E a (I.indicator 1) = val ((D.aux_sym_2836 β fun α => E (some α)).step a) * D.m.real I := by
  have := D.aux_lem_29987
  have aux_sym_8338 : ∀ {I : Set ℝ}, MeasurableSet I → aux_sym_5666 p (I.indicator 1) := (aux_sym_5666.const 1).aux_decl_155
  have le : ∀ I, MeasurableSet I → D.zmodNnrealOptionDef β E a (I.indicator 1) ≤ D.m.real I := fun I hI =>
    (aux_sym_6440.aux_le_lem_9981 _ _ _).trans_eq (D.indicator_eq_of_measurable_lem_8 hE hI)
  obtain ⟨ν, _, hν⟩ := measurable_measure_eq_lem D.m (fun I => D.zmodNnrealOptionDef β E a (I.indicator 1))
    (fun _ _ => aux_sym_6440.aux_le_lem_4849 _ _ _) le fun I I' hI hI' hd => by
      rw [Set.indicator_union_of_disjoint hd, ← D.aux_eq_lem_10238 hβ hE a (aux_sym_8338 hI) (aux_sym_8338 hI') fun μ => by
        rw [← Set.inter_indicator_mul, hd.inter_eq, Set.indicator_empty]]
      rfl
  have total := hν _ .univ
  rw [Set.indicator_univ, D.log_eq_lem_83 hβ hE] at total
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, val ((D.aux_sym_2836 β fun α => E (some α)).step a) = s := ⟨⟨_, aux_sym_7861.aux_sym_10201 _⟩, rfl⟩
  rw [hs] at total ⊢
  rw [← hν I hI]
  rcases eq_or_ne s 0 with rfl | h0
  · exact le_antisymm ((measureReal_mono I.subset_univ).trans_eq (by simpa using total))
      (by simp)
  have supp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := (measureReal_eq_zero_iff).1 (le_antisymm (by
    rw [hν _ measurableSet_Ico.compl]
    exact (le _ measurableSet_Ico.compl).trans_eq ((measureReal_eq_zero_iff).2 D.aux_eq_zero_lem_292)) measureReal_nonneg)
  have inv : ν.map (aux_sym_7321 p √2) = ν := Measure.ext fun I hI => (measureReal_eq_measureReal_iff).1 (by
    rw [map_measureReal_apply (measurable_lem_28 _) hI, hν _ (measurable_lem_28 _ hI), hν _ hI,
      ← D.aux_eq_lem_15466 hβ hE a (aux_sym_8338 hI)]
    rfl)
  have eq := eq_of_measure_log_lem_2 hp (s⁻¹ • ν) (by rw [Measure.smul_apply, supp, _root_.smul_zero])
    (by rw [measureReal_nnreal_smul_apply, total, NNReal.coe_inv, inv_mul_cancel_left₀ (NNReal.coe_ne_zero.2 h0)])
    (by rw [Measure.map_smul _ (measurable_lem_28 _).aemeasurable, inv])
  rw [D.aux_sym_3515 hp, ← eq, measureReal_nnreal_smul_apply, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

private theorem of_nnreal_lem_270 (hp : 3 ≤ p) (f : SimpleFunc ℝ ℝ≥0) :
    D.zmodNnrealOptionDef β E a f = val ((D.aux_sym_2836 β fun α => E (some α)).step a) * aux_sym_2804 (D.aux_sym_2265 f (E none)) ^ 2 := by
  induction f using SimpleFunc.induction with
  | @const c I hI =>
    have e : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) = c • I.indicator 1 := by
      ext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    have aux_sym_8338 : aux_sym_5666 p (I.indicator 1) := (aux_sym_5666.const 1).aux_decl_155 hI
    rw [e, D.eq_of_nnreal_lem_274 hβ hE a aux_sym_8338, D.smul aux_sym_8338 (hE.aux_sym_62 none), aux_eq_lem_14871, mul_pow, D.indicator_eq_of_measurable_lem_8 hE hI,
      D.indicator_eq_of_measurable_lem_3 hβ hE a hp hI]
    ring
  | @add f g hd hf hg =>
    have pf : aux_sym_5666 p f := of_nnreal_lem_181 f
    have aux_sym_6909 : aux_sym_5666 p g := of_nnreal_lem_181 g
    have zero : ∀ μ, f μ * g μ = 0 := fun μ => by
      by_contra h
      exact Set.disjoint_left.1 hd (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
    rw [SimpleFunc.coe_add, D.aux_eq_lem_10238 hβ hE a pf aux_sym_6909 zero, hf, hg, D.add pf aux_sym_6909 (hE.aux_sym_62 none), aux_eq_lem_15214,
      D.aux_sym_4277 pf aux_sym_6909 (hE.aux_sym_62 none)]
    simp only [← NNReal.coe_mul, zero, NNReal.coe_zero, integral_zero]
    ring

theorem aux_eq_lem_12283 (hp : 3 ≤ p) (hγ : aux_sym_5666 p γ) :
    D.zmodNnrealOptionDef β E a γ = val ((D.aux_sym_2836 β fun α => E (some α)).step a) * aux_sym_2804 (D.aux_sym_2265 γ (E none)) ^ 2 := by
  have := D.aux_lem_29987
  obtain ⟨f, hf⟩ := hγ.integral_tendsto_exists_of_measure_lem D.aux_eq_zero_lem_292
  have aux_sym_3679 : Tendsto (fun n => dist (D.aux_sym_2265 (f n) (E none)) (D.aux_sym_2265 γ (E none))) atTop (𝓝 0) := by
    simpa only [← D.aux_sym_4449 (of_nnreal_lem_181 _) hγ (hE.aux_sym_62 none), Real.sqrt_sq dist_nonneg, Real.sqrt_zero]
      using hf.sqrt
  have h_step_32661 : Tendsto (fun n => √(D.zmodNnrealOptionDef β E a (f n))) atTop (𝓝 √(D.zmodNnrealOptionDef β E a γ)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => D.dist_le_lem_157 hβ hE a (of_nnreal_lem_181 _) hγ) aux_sym_3679)
  have h_step_52659 := ((((tendsto_iff_dist_tendsto_zero.2 aux_sym_3679).dist (tendsto_const_nhds (x := 0))).pow 2).const_mul
    (val ((D.aux_sym_2836 β fun α => E (some α)).step a))).sqrt
  simp only [D.of_nnreal_lem_270 hβ hE a hp] at h_step_32661
  exact (Real.sqrt_inj (aux_sym_6440.aux_le_lem_4849 _ _ _) (mul_nonneg (aux_sym_7861.aux_sym_10201 _) (sq_nonneg _))).1
    (tendsto_nhds_unique h_step_32661 h_step_52659)
end AuxNs413

end aux_sym_4249.aux_sym_1256
