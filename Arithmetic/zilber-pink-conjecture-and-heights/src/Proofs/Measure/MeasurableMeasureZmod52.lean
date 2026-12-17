module

public import Proofs.Measure.MeasurableMeasureIntegrable151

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

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W)

namespace AuxNs413

variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, aux_sym_5666 p (β α))
  {E : Option σ → aux_sym_1797 → ZMod p} (hE : AuxNs2909 fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def zmodNnrealOptionDef (β : σ → ℝ → ℝ≥0) (E : Option σ → aux_sym_1797 → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  aux_sym_6440.integralDef_10 (D.aux_sym_2265 γ (E none)) (D.aux_sym_2836 β fun α => E (some α)) a

private lemma of_zmod_option_lem {E : Option σ → aux_sym_1797 → ZMod p}
    (hE : AuxNs2909 fun ω o => E o ω) : AuxNs2909 fun ω α => E (some α) ω :=
  AuxNs2909.aux_sym_89 hE (Option.some_injective σ)

private lemma aux_lem_16044 (D : AuxNs413 W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, aux_sym_5666 p (β α)) {E : Option σ → aux_sym_1797 → ZMod p}
    (hE : AuxNs2909 fun ω o => E o ω) :
    aux_sym_34 (fun ω o => E o ω) (D.aux_sym_2836 β fun α => E (some α)) :=
  aux_sym_34.mono (AuxNs413.of_nnreal_lem_146 D hβ (of_zmod_option_lem hE))
    fun _ _ hω => funext fun α => congrFun hω (some α)

private lemma measure_exists_lem (D : AuxNs413 W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, aux_sym_5666 p (β α)) {E : Option σ → aux_sym_1797 → ZMod p}
    (hE : AuxNs2909 fun ω o => E o ω) {γ γ' : ℝ → NNReal} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') :
    ∃ (ν : Measure (Option (Option σ) → ℝ)) (_ : IsFiniteMeasure ν)
      (Φ : aux_sym_6440.Flat (W.M.Sub Unit) ν) (f f' g : (Option (Option σ) → ℝ) → ℝ),
      Φ.Rep f (D.aux_sym_2265 γ (E none)) ∧ Φ.Rep f' (D.aux_sym_2265 γ' (E none)) ∧
        Φ.Rep g (D.aux_sym_2836 β fun α => E (some α)) := by
  obtain ⟨ν, hν, Φ, hΦ⟩ := AuxNs413.aux_lem_3230 D hE
    (J := Option (Option σ))
    (fun j => j.elim none id) (fun j => j.elim γ' fun o => o.elim γ β)
    (by rintro (_ | _ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, hν, Φ, fun ω => ω (some none), fun ω => ω none, fun ω => ∑ α, ω (some (some α)),
    hΦ (some none), hΦ none, sum_mem_of_measurable_measure_lem Finset.univ fun α => hΦ (some (some α))⟩

private lemma indicator_of_measurable_lem {I : Set ℝ} (hI : MeasurableSet I) : aux_sym_5666 p (I.indicator 1) :=
  ⟨measurable_one.indicator hI, ⟨1, by
    rintro _ ⟨μ, -, rfl⟩
    by_cases hμ : μ ∈ I <;> simp [hμ]⟩⟩

private lemma indicator_eq_of_measurable_lem_8 (D : AuxNs413 W)
    {e : aux_sym_1797 → ZMod p} (he : AuxNs2909 e) {I : Set ℝ} (hI : MeasurableSet I) :
    aux_sym_10020.aux_sym_2804 (D.aux_sym_2265 (I.indicator 1) e) ^ 2 = D.m.real I := by
  rw [← aux_sym_10020.aux_sym_2604, AuxNs413.aux_sym_4277 D (indicator_of_measurable_lem hI)
    (indicator_of_measurable_lem hI) he]
  have hsq : ∀ μ, ((I.indicator 1 μ : NNReal) : ℝ) * (I.indicator 1 μ : NNReal) =
      I.indicator (1 : ℝ → ℝ) μ := by
    intro μ
    by_cases hμ : μ ∈ I <;> simp [hμ]
  simp_rw [hsq]
  exact integral_indicator_one hI

include hβ hE

omit [W.IsDense] in
theorem eq_of_zmod_option_lem (hγ : aux_sym_5666 p γ) {E' : Option σ → aux_sym_1797 → ZMod p} (h_step_42058 : AuxNs2909 fun ω o => E' o ω) :
    D.zmodNnrealOptionDef β E a γ = D.zmodNnrealOptionDef β E' a γ := by
  obtain ⟨g, hg⟩ := AuxNs2909.aux_lem_28708 hE h_step_42058
  have hb : g • D.aux_sym_2265 γ (E none) = D.aux_sym_2265 γ (E' none) := by
    rw [D.eqv γ hγ g _ (AuxNs2909.aux_sym_62 hE none), hg]
  have hr : g • D.aux_sym_2836 β (fun α => E (some α)) = D.aux_sym_2836 β fun α => E' (some α) := by
    rw [AuxNs413.eq_of_nnreal_lem_543 D g hβ (of_zmod_option_lem hE)]
    simp only [hg]
  show aux_sym_6440.integralDef_10 _ _ a = aux_sym_6440.integralDef_10 _ _ a
  rw [← hb, ← hr, aux_eq_lem_10591]

theorem eq_of_nnreal_lem_274 (hγ : aux_sym_5666 p γ) (c : ℝ≥0) : D.zmodNnrealOptionDef β E a (c • γ) = c ^ 2 * D.zmodNnrealOptionDef β E a γ := by
  obtain ⟨ν, hν, Φ, f, -, g, hf, -, hg⟩ := measure_exists_lem D hβ hE hγ hγ
  show aux_sym_6440.integralDef_10 _ _ a = _ * aux_sym_6440.integralDef_10 _ _ a
  rw [AuxNs413.smul D hγ (AuxNs2909.aux_sym_62 hE none)]
  exact aux_sym_6440.Flat.eq_of_nnreal_lem_544 hf hg c a

theorem dist_le_lem_157 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') :
    |√(D.zmodNnrealOptionDef β E a γ) - √(D.zmodNnrealOptionDef β E a γ')| ≤ dist (D.aux_sym_2265 γ (E none)) (D.aux_sym_2265 γ' (E none)) := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := measure_exists_lem D hβ hE hγ hγ'
  exact aux_sym_6440.Flat.dist_le_lem_13 hf hf' hg a

theorem aux_eq_lem_10238 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.zmodNnrealOptionDef β E a (γ + γ') = D.zmodNnrealOptionDef β E a γ + D.zmodNnrealOptionDef β E a γ' := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := measure_exists_lem D hβ hE hγ hγ'
  have he := AuxNs2909.aux_sym_62 hE none
  have hz := AuxNs413.of_nnreal_lem_146 D hβ (of_zmod_option_lem hE)
  have hip : aux_sym_10020.aux_sym_6129 (D.aux_sym_2265 γ (E none)) (D.aux_sym_2265 γ' (E none)) = 0 := by
    rw [AuxNs413.aux_sym_4277 D hγ hγ' he]
    simp [← NNReal.coe_mul, h]
  have h_step_45571 : aux_sym_10020.aux_sym_6129 (D.aux_sym_2265 γ (E none)) (D.aux_sym_2836 β fun α => E (some α)) = 0 :=
    AuxNs413.aux_eq_zero_lem_2042 D hγ hE (i := some) (fun t => Option.some_ne_none t) hz
  show aux_sym_6440.integralDef_10 _ _ a = aux_sym_6440.integralDef_10 _ _ a + aux_sym_6440.integralDef_10 _ _ a
  rw [AuxNs413.add D hγ hγ' he]
  exact AuxNs413.aux_eq_lem_1916 D hγ he hE.1
    (AuxNs413.aux_sym_9578 D hγ' hE none) (aux_lem_16044 D hβ hE) hip h_step_45571 hf hf' hg a

theorem log_eq_lem_83 : D.zmodNnrealOptionDef β E a 1 = val ((D.aux_sym_2836 β fun α => E (some α)).step a) * Real.log p := by
  have he := AuxNs2909.aux_sym_62 hE none
  have hind := AuxNs2909.aux_lem_20109 hE (a := none) (i := some)
    fun t => Option.some_ne_none t
  have hz := AuxNs413.of_nnreal_lem_146 D hβ (of_zmod_option_lem hE)
  show aux_sym_6440.integralDef_10 _ _ a = _
  rw [D.one _ he, aux_sym_6440.aux_eq_lem_11372 (aux_eq_lem_8116 hind hz) a,
    aux_eq_lem_12804 he.1, AuxNs2909.H he, ZMod.card]

private abbrev optionDef_134 (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem aux_eq_lem_15466 (hγ : aux_sym_5666 p γ) : D.zmodNnrealOptionDef β E a (γ ∘ aux_sym_7321 p √2) = D.zmodNnrealOptionDef β E a γ := by
  let q : Option σ → ℕ := fun o => o.elim 2 fun _ => 1
  have hq : ∀ o, 0 < q o := by rintro (_ | _) <;> simp [q]
  obtain ⟨E', h_step_42058⟩ := zmod_exists_of_prime_lem_2 p ((o : Option σ) × Fin (q o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ := AuxNs413.aux_decl_196 D q hq hE h_step_42058
  have h2 : (√2 : ℝ) = √((2 : ℕ) : ℝ) := by norm_num
  rw [h2]
  set h_step_33473 := γ ∘ aux_sym_7321 p √((2 : ℕ) : ℝ)
  have h_step_35625 : aux_sym_5666 p h_step_33473 := aux_sym_5666.aux_sym_7321 hγ (Real.sqrt_pos.2 (by norm_num))
  let i : Fin 2 → Option σ → (o : Option σ) × Fin (q o) := fun l o =>
    o.elim ⟨none, l⟩ fun α => ⟨some α, ⟨0, Nat.one_pos⟩⟩
  have hi : ∀ l, Function.Injective (i l) := by
    intro l
    rintro (_ | α) (_ | α') hh
    · rfl
    · exact absurd (congrArg Sigma.fst hh) nofun
    · exact absurd (congrArg Sigma.fst hh) nofun
    · exact congrArg some (Option.some.inj (congrArg Sigma.fst hh))
  let b : Fin 2 → W.M.F := fun l => D.aux_sym_2265 h_step_33473 (E' (i l none))
  let y : W.M.F := D.aux_sym_2836 β fun α => E' (i 0 (some α))
  have h_step_53596 : ∀ l, AuxNs2909 fun ω o => E' (i l o) ω := fun l => AuxNs2909.aux_sym_89 h_step_42058 (hi l)
  have hbx : D.aux_sym_2265 γ (E none) = aux_sym_3844.aux_decl_926 φ hφ (x (none, ⟨γ, hγ⟩)) := (hx none ⟨γ, hγ⟩).1.symm
  have hrx : (D.aux_sym_2836 β fun α => E (some α)) =
      aux_sym_3844.aux_decl_926 φ hφ (aux_sym_4518 Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) := by
    rw [eq_of_finset_lem_145]
    exact congrArg _ <| funext fun α => (hx (some α) ⟨β α, hβ α⟩).1.symm
  have h_step_4491 : aux_sym_3844.aux_decl_926 ψ hψ (x (none, ⟨γ, hγ⟩)) =
      (NNReal.sqrt ((2 : ℕ) : NNReal))⁻¹ • aux_sym_4518 (Finset.univ : Finset (Fin 2)) b :=
    (hx none ⟨γ, hγ⟩).2
  have h_step_32874 : aux_sym_3844.aux_decl_926 ψ hψ (aux_sym_4518 Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
    rw [eq_of_finset_lem_145]
    refine congrArg (aux_sym_4518 Finset.univ) (funext fun α => ?_)
    have hs : NNReal.sqrt ((q (some α) : ℕ) : NNReal) = 1 := by simp [q]
    have aux_sym_3753 : (Finset.univ : Finset (Fin (q (some α)))) = {⟨0, Nat.one_pos⟩} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun l _ => Fin.ext (by
        have := l.2
        simp only [q, Option.elim_some] at this
        simp only
        omega)⟩
    rw [(hx (some α) ⟨β α, hβ α⟩).2, hs, inv_one, one_smul, aux_sym_3753]
    simp only [aux_sym_4518, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rw [aux_sym_7494, aux_sym_3680]
    exact AuxNs413.aux_eq_lem_16186 D (hβ α) (AuxNs2909.aux_sym_62 h_step_42058 _) (q := q (some α)) (n := 0)
      (by simp [q])
  obtain ⟨ν, hν, Φ, hΦ⟩ := AuxNs413.aux_lem_3230 D h_step_42058 (J := Fin 2 ⊕ σ)
    (Sum.elim (fun l => i l none) fun α => i 0 (some α)) (Sum.elim (fun _ => h_step_33473) β)
    (by rintro (_ | α); exacts [h_step_35625, hβ α])
  have hb : ∀ l, Φ.Rep (fun ω => ω (Sum.inl l)) (b l) := fun l => hΦ (Sum.inl l)
  have hy : Φ.Rep (fun ω => ∑ α, ω (Sum.inr α)) y := sum_mem_of_measurable_measure_lem Finset.univ fun α => hΦ (Sum.inr α)
  have hB : aux_sym_4518 Finset.univ b = aux_sym_10020.box (b 0) (b 1) := by
    have := sum_mem_of_measurable_measure_lem Finset.univ hb
    simp only [Fin.sum_univ_two] at this
    exact aux_sym_6440.Flat.aux_lem_392 this (Φ.add (hb 0) (hb 1))
  have h_step_41500 : aux_sym_34 (fun ω (_ : Unit) => E' (i 1 none) ω) (b 1) :=
    aux_sym_34.mono (Eqv.aux_sym_35 (D.eqv h_step_33473 h_step_35625) (AuxNs2909.aux_sym_62 h_step_42058 _))
      fun _ _ hω => congrFun hω ()
  have h_step_54704 : aux_sym_34 (fun ω α => E' (i 0 (some α)) ω) y :=
    AuxNs413.of_nnreal_lem_146 D hβ (AuxNs2909.aux_sym_89 h_step_42058 fun α α' hh => Option.some.inj (hi 0 hh))
  have hip : aux_sym_10020.aux_sym_6129 (b 0) (b 1) = 0 :=
    AuxNs413.aux_eq_zero_lem_2042 D h_step_35625 h_step_42058 (i := fun _ : Unit => i 1 none)
      (fun _ hh => absurd (congrArg (fun s => s.2.val) hh) (by simp [i])) h_step_41500
  have h_step_45571 : aux_sym_10020.aux_sym_6129 (b 0) y = 0 :=
    AuxNs413.aux_eq_zero_lem_2042 D h_step_35625 h_step_42058 (i := fun α => i 0 (some α))
      (fun _ hh => by have := congrArg Sigma.fst hh; simp [i] at this) h_step_54704
  have hsplit : aux_sym_6440.integralDef_10 (aux_sym_10020.box (b 0) (b 1)) y a = aux_sym_6440.integralDef_10 (b 0) y a + aux_sym_6440.integralDef_10 (b 1) y a :=
    AuxNs413.aux_eq_lem_1916 D h_step_35625 (AuxNs2909.aux_sym_62 h_step_42058 _) h_step_42058.1
      (AuxNs413.aux_sym_9578 D h_step_35625 h_step_42058 _)
      (aux_sym_34.mono h_step_54704 fun _ _ hω => funext fun α => congrFun hω _)
      hip h_step_45571 (hb 0) (hb 1) hy a
  have hconj : ∀ l, aux_sym_6440.integralDef_10 (b l) y a = D.zmodNnrealOptionDef β E a h_step_33473 := by
    intro l
    rw [← eq_of_zmod_option_lem D hβ (h_step_53596 l) a h_step_35625 hE]
    rfl
  show _ = aux_sym_6440.integralDef_10 _ _ a
  rw [hbx, hrx, aux_eq_lem_5439, ← aux_eq_lem_5439 ψ hψ, h_step_4491, h_step_32874, hB,
    aux_sym_6440.Flat.eq_of_nnreal_lem_544 (Φ.add (hb 0) (hb 1)) hy, hsplit, hconj, hconj]
  have hc : (((NNReal.sqrt ((2 : ℕ) : NNReal))⁻¹ : NNReal) : ℝ) ^ 2 = 1 / 2 := by
    push_cast
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hc]
  ring

theorem indicator_eq_of_measurable_lem_3 (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.zmodNnrealOptionDef β E a (I.indicator 1) = val ((D.aux_sym_2836 β fun α => E (some α)).step a) * D.m.real I := by
  have he := AuxNs2909.aux_sym_62 hE none
  have := AuxNs413.aux_lem_29987 D
  set s := val ((D.aux_sym_2836 β fun α => E (some α)).step a)
  obtain ⟨ν, hν, h_step_52292⟩ := measurable_measure_eq_lem D.m (fun J => D.zmodNnrealOptionDef β E a (J.indicator 1))
    (fun _ _ => aux_sym_6440.aux_le_lem_4849 _ _ _)
    (fun _ aux_sym_5952 => (aux_sym_6440.aux_le_lem_9981 _ _ _).trans (indicator_eq_of_measurable_lem_8 D he aux_sym_5952).le)
    (fun J J' aux_sym_5952 hJ' hd => by
      rw [Set.indicator_union_of_disjoint hd]
      refine aux_eq_lem_10238 D hβ hE a (indicator_of_measurable_lem aux_sym_5952) (indicator_of_measurable_lem hJ') fun μ => ?_
      by_cases hμ : μ ∈ J
      · simp [hμ, Set.disjoint_left.1 hd hμ]
      · simp [hμ])
  have huniv : ν.real Set.univ = s * Real.log p := by
    rw [h_step_52292 _ MeasurableSet.univ, Set.indicator_univ]
    exact log_eq_lem_83 D hβ hE a
  rw [← h_step_52292 I hI, AuxNs413.aux_sym_3515 D hp]
  have aux_sym_5417 : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  rcases eq_or_ne s 0 with h0 | h0
  · rw [h0, zero_mul] at huniv ⊢
    exact le_antisymm (huniv ▸ measureReal_mono (Set.subset_univ I)) measureReal_nonneg
  have hs : 0 < s := by
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · nlinarith [measureReal_nonneg (μ := ν) (s := Set.univ)]
    · exact h1
  have hsupp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
    have aux_sym_5952 : MeasurableSet (Set.Ico 1 (p : ℝ))ᶜ := measurableSet_Ico.compl
    have hle := (h_step_52292 _ aux_sym_5952).trans_le ((aux_sym_6440.aux_le_lem_9981 _ _ _).trans (indicator_eq_of_measurable_lem_8 D he aux_sym_5952).le)
    have hm0 : D.m.real (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
      simp [measureReal_def, AuxNs413.aux_eq_zero_lem_292 D]
    rw [hm0] at hle
    exact (measureReal_eq_zero_iff (measure_ne_top ν _)).1 (le_antisymm hle measureReal_nonneg)
  have h_step_47203 : Measure.map (aux_sym_7321 p √2) ν = ν := by
    refine Measure.ext fun J aux_sym_5952 => ?_
    have hJ' : MeasurableSet (aux_sym_7321 p √2 ⁻¹' J) := measurable_lem_28 _ aux_sym_5952
    rw [Measure.map_apply (measurable_lem_28 (p := p) _) aux_sym_5952, ← ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top ν _) (measure_ne_top ν _)]
    change ν.real _ = ν.real _
    rw [h_step_52292 _ hJ', h_step_52292 _ aux_sym_5952]
    have hind : (aux_sym_7321 p √2 ⁻¹' J).indicator (1 : ℝ → NNReal) = J.indicator 1 ∘ aux_sym_7321 p √2 := by
      funext μ
      by_cases hμ : aux_sym_7321 p √2 μ ∈ J <;> simp [hμ]
    rw [hind]
    exact aux_eq_lem_15466 D hβ hE a (indicator_of_measurable_lem aux_sym_5952)
  set c : NNReal := (Real.toNNReal s)⁻¹
  have hc : (c : ℝ) = s⁻¹ := by simp [c, hs.le]
  have h_step_38824 : ∀ J, (c • ν).real J = s⁻¹ * ν.real J := fun J => by
    simp [measureReal_def, hc]
  have h_step_14570 := eq_of_measure_log_lem_2 hp (c • ν)
    (by simp [hsupp])
    (by rw [h_step_38824, huniv]; field_simp)
    (by rw [Measure.map_smul, h_step_47203]; exact (measurable_lem_28 (p := p) _).aemeasurable)
  rw [← h_step_14570, h_step_38824]
  field_simp

private lemma of_nnreal_lem_270 (hp : 3 ≤ p) (f : SimpleFunc ℝ NNReal) :
    D.zmodNnrealOptionDef β E a f =
      val ((D.aux_sym_2836 β fun α => E (some α)).step a) * aux_sym_10020.aux_sym_2804 (D.aux_sym_2265 f (E none)) ^ 2 := by
  have he := AuxNs2909.aux_sym_62 hE none
  refine SimpleFunc.induction (fun c {I} hI => ?_) (fun f g hdis hf hg => ?_) f
  · have hpc : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) =
        c • I.indicator 1 := by
      funext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    rw [hpc, eq_of_nnreal_lem_274 D hβ hE a (indicator_of_measurable_lem hI) c, indicator_eq_of_measurable_lem_3 D hβ hE a hp hI,
      AuxNs413.smul D (indicator_of_measurable_lem hI) he, aux_sym_10020.aux_eq_lem_14871, mul_pow,
      indicator_eq_of_measurable_lem_8 D he hI]
    ring
  · have hfg : ∀ μ, f μ * g μ = 0 := by
      intro μ
      by_cases hfμ : f μ = 0
      · simp [hfμ]
      · have h_step_16997 := Set.disjoint_left.1 hdis (Function.mem_support.2 hfμ)
        simp only [Function.mem_support, not_not] at h_step_16997
        simp [h_step_16997]
    have hip : aux_sym_10020.aux_sym_6129 (D.aux_sym_2265 f (E none)) (D.aux_sym_2265 g (E none)) = 0 := by
      rw [AuxNs413.aux_sym_4277 D (of_nnreal_lem_181 f) (of_nnreal_lem_181 g) he]
      simp [← NNReal.coe_mul, hfg]
    rw [SimpleFunc.coe_add, aux_eq_lem_10238 D hβ hE a (of_nnreal_lem_181 f) (of_nnreal_lem_181 g) hfg,
      hf, hg, AuxNs413.add D (of_nnreal_lem_181 f) (of_nnreal_lem_181 g) he,
      aux_sym_10020.aux_eq_lem_15214, hip]
    ring

theorem aux_eq_lem_12283 (hp : 3 ≤ p) (hγ : aux_sym_5666 p γ) :
    D.zmodNnrealOptionDef β E a γ = val ((D.aux_sym_2836 β fun α => E (some α)).step a) * aux_sym_2804 (D.aux_sym_2265 γ (E none)) ^ 2 := by
  have he := AuxNs2909.aux_sym_62 hE none
  have := AuxNs413.aux_lem_29987 D
  set s := val ((D.aux_sym_2836 β fun α => E (some α)).step a)
  have hs : 0 ≤ s := by
    have h1 := log_eq_lem_83 D hβ hE a
    have h2 : 0 ≤ D.zmodNnrealOptionDef β E a 1 := aux_sym_6440.aux_le_lem_4849 _ _ _
    have aux_sym_5417 : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    rw [h1] at h2
    exact nonneg_of_mul_nonneg_left h2 aux_sym_5417
  obtain ⟨f, hf⟩ := aux_sym_5666.integral_tendsto_exists_of_measure_lem hγ
    (AuxNs413.aux_eq_zero_lem_292 D)
  set b := D.aux_sym_2265 γ (E none)
  have hd : Filter.Tendsto (fun n => dist (D.aux_sym_2265 (f n) (E none)) b) Filter.atTop (nhds 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hf
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← AuxNs413.aux_sym_4449 D (of_nnreal_lem_181 (f n)) hγ he,
      Real.sqrt_sq dist_nonneg]
  have hu : Filter.Tendsto (fun n => √(D.zmodNnrealOptionDef β E a (f n))) Filter.atTop
      (nhds √(D.zmodNnrealOptionDef β E a γ)) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hd)
    rw [Real.norm_eq_abs]
    exact dist_le_lem_157 D hβ hE a (of_nnreal_lem_181 (f n)) hγ
  have aux_sym_6589 : Filter.Tendsto (fun n => √(D.zmodNnrealOptionDef β E a (f n))) Filter.atTop
      (nhds (√s * aux_sym_10020.aux_sym_2804 b)) := by
    have hmul := hd.const_mul √s
    rw [mul_zero] at hmul
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hmul)
    rw [of_nnreal_lem_270 D hβ hE a hp (f n), Real.sqrt_mul hs, Real.sqrt_sq (aux_sym_10020.aux_sym_6881 _),
      Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ 0) (Real.sqrt_nonneg s)
  have hlim := tendsto_nhds_unique hu aux_sym_6589
  have h0 : 0 ≤ D.zmodNnrealOptionDef β E a γ := aux_sym_6440.aux_le_lem_4849 _ _ _
  rw [← Real.sq_sqrt h0, hlim, mul_pow, Real.sq_sqrt hs]

end AuxNs413

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
