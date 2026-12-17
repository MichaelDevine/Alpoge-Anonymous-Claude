module
public import Proofs.Topology.ZmodPrimeFilter21
public import Proofs.Measure.MeasureTendstoEventuallyDefs2
public import Proofs.Measure.MeasurePrimeFilterMem2
public import Proofs.Measure.MeasureEventuallyFilterLe11
public import Proofs.Measure.MeasurableMeasureZmod38
import Proofs.Measure.MeasureZmodTendsto5
import Proofs.Topology.AlgHomZmodPrimeEq
import Proofs.Topology.ZmodPrimeTendstoLe3

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open AuxNs1028 AuxNs1028.AuxNs5013

theorem eventually_eq_of_zmod_tendsto_lem {R : AuxNs6363} (S : AuxStruct10 R) (aux_sym_4428 aux_sym_10812 : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, AuxNs5297 (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => aux_sym_4428 i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (h_step_32661 : Tendsto (fun i => aux_sym_10812 i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.filterComapDef, ZmodDistNnrealStruct (ζ p) (aux_sym_4428 p.1) (aux_sym_10812 p.1) (S.lam p.1))
    (aux_sym_3679 : ∀ ε > 0, ∀ᶠ p in R.filterComapDef, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), AuxNs2909 (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : AuxStruct10 R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.aux_sym_4428 = aux_sym_4428 ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : aux_sym_1256.zmodPrimeDef_17 p.2, AuxNs5297 (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.filterComapDef, q p _ (ζ p)) → ∀ᶠ p in R.filterComapDef, q p _ (S'.ζ p) := by
  refine ⟨{ S with
      aux_sym_4428 := aux_sym_4428, aux_sym_10812 := aux_sym_10812, tendsto_nhds_fld_2 := lim, tendsto_nhds_fld := h_step_32661, ζ := ζ, aux_sym_9699 := zeta,
      aux_sym_3671 := fun α γ a k ε aux_sym_8036 ha hε => AuxNs3623.eventually_of_tendsto_nhds_lem_2 lim aux_sym_3679 k aux_sym_8036 ha hε,
      lift := fun z hz j => ?_ }, rfl, rfl, rfl, fun q h => h⟩
  obtain ⟨L, y, E, hL, hy, hD, hE, red⟩ := S.lift z hz j
  exact ⟨L, y, E, hL, hy, hD, hE, AuxNs3623.dist_of_zmod_eventually_lem aux_sym_3679 hE.1 red⟩

theorem eventually_eq_lem_31 {A : aux_sym_279} (d : AuxNs273 A) {C} (hA : d.aux_decl_646 C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : AuxNs6363) : ∃ S : AuxStruct10 R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.filterComapDef, AuxNs124 (S.ζ p) (S.aux_sym_4428 p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, hT, hκ, hκ₁⟩ := AuxNs3623.tendsto_eventually_le_lem (aux_lem_16226 d hA) R.n h0 h1
  have h_step_4137 : Tendsto R.J (R.U : Filter ℕ) atTop := R.aux_sym_5952.mono_left R.hU
  have aux_sym_9646 : ∀ᶠ i in atTop, 3 ≤ Real.log (R.J i) := R.aux_sym_5952.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  have hT₁ := hT.mono fun _ h => h.1
  let S : AuxStruct10 R :=
    { A := A, d := d, c₀ := C, hA := hA, lam := fun i => aux_sym_7722 b (R.J i)
      aux_sym_9372 := tendsto_nat_ceil_atTop.comp ((tendsto_log_lem (by omega)).comp R.aux_sym_5952)
      aux_sym_6560 := aux_sym_9646.mono fun i h => (le_self_pow₀ (by linarith) (by omega)).trans aux_le_lem_9632
      aux_sym_1290 := by
        filter_upwards [aux_sym_9646, R.aux_sym_5952.eventually (eventually_filter_le_lem_100 (b + 1) (s := 1 / 20) (by norm_num))]
          with i h h'
        exact (log_le_lem_123 h).trans h'
      κ := (1 - θ ^ 2) / 2, κ₁ := 1 - θ, fld_2002 := by nlinarith
      aux_sym_4428 := fun i => aux_sym_10288 (R.J i) (Λ (R.J i)), aux_sym_10812 := fun i => aux_sym_4666 (R.J i) (Λ (R.J i))
      tendsto_nhds_fld_2 := hκ.comp h_step_4137, tendsto_nhds_fld := hκ₁.comp h_step_4137
      ζ := fun p => ζ (R.J p.1) p.2
      aux_sym_9699 := eventually_of_filter_lem_3 hT₁
      aux_sym_3671 := fun α γ a k ε aux_sym_8036 ha hε => eventually_of_tendsto_nhds_lem hT₁ hκ k aux_sym_8036 ha hε
      lift := fun z hz j => aux_lem_477 hA hb hT₁ hκ hz j }
  have aux_sym_5309 : ∀ᶠ p in R.filterComapDef, AuxNs3623.AuxNs5031 (AuxNs5013.aux_sym_36 (R.J p.1)) (Λ (R.J p.1)) (aux_sym_7722 b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [R.tendsto_filter_lem_3.eventually (aux_sym_6637 (R := R) hT), eventually_le_lem_42 (R := R)] with p h hw
    exact h.2 p.2 hw.1 hw.2
  have aux_sym_5639 : ∀ᶠ J in atTop, 0 < AuxNs5013.aux_sym_36 J ∧ AuxNs5013.aux_sym_36 J < 1 / 4 ∧ ∀ l ∈ Λ J, 0 < l :=
    hT₁.mono fun J h => ⟨(aux_lem_23256 h.aux_sym_9646).1, (aux_lem_23256 h.aux_sym_9646).2, fun l hl => (h.mem l hl).1⟩
  have lim : Tendsto (fun i => finsetSumDef_40 (AuxNs5013.aux_sym_36 (R.J i)) (Λ (R.J i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 S.κ) := by
    refine (AuxNs3623.tendsto_nhds_of_eventually_lem_8 (f := fun J => aux_sym_10288 J (Λ J)) (l := fun J => (aux_sym_7722 b J : ℝ) ^ 2)
      (g := fun J => finsetSumDef_40 (AuxNs5013.aux_sym_36 J) (Λ J)) 2 (fun _ => by positivity) hκ ?_).comp h_step_4137
    exact aux_sym_5639.mono fun J h => AuxNs3623.sum_le_lem_170 h.1 h.2.1 h.2.2
  have h_step_32661 : Tendsto (fun i => finsetSumDef_33 (AuxNs5013.aux_sym_36 (R.J i)) (Λ (R.J i)) / (S.lam i : ℝ)) (R.U : Filter ℕ)
      (𝓝 S.κ₁) := by
    refine (AuxNs3623.tendsto_nhds_of_eventually_lem_8 (f := fun J => aux_sym_4666 J (Λ J)) (l := fun J => (aux_sym_7722 b J : ℝ))
      (g := fun J => finsetSumDef_33 (AuxNs5013.aux_sym_36 J) (Λ J)) 1 (fun _ => by positivity) hκ₁ ?_).comp h_step_4137
    refine aux_sym_5639.mono fun J h => ?_
    obtain ⟨lo, hi⟩ := AuxNs3623.sum_le_lem_208 h.1 h.2.1 h.2.2
    exact ⟨lo, by rwa [pow_one]⟩
  have aux_sym_3679 : ∀ ε > 0, ∀ᶠ p in R.filterComapDef, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), AuxNs2909 (fun ω α => E α ω) →
      dist (ζ' (R.J p.1) p.2 E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1 := by
    intro ε hε
    have small : ∀ᶠ J in atTop, √(2 * R.n) * AuxNs5013.aux_sym_36 J ≤ ε :=
      ((tendsto_nhds_lem_144.const_mul _).eventually (gt_mem_nhds (by rwa [mul_zero]))).mono fun _ h => h.le
    filter_upwards [aux_sym_5309, R.tendsto_filter_lem_3.eventually (aux_sym_6637 (R := R) small)] with p h hs σ _ _ E a hE
    refine (h.aux_sym_3679 E a hE).trans ?_
    rw [NNReal.coe_natCast]
    gcongr
  obtain ⟨S', e, e₁, hkp, hq⟩ := eventually_eq_of_zmod_tendsto_lem S _ _ (fun p => ζ' (R.J p.1) p.2) lim h_step_32661
    (aux_sym_5309.mono fun _ h => h.aux_sym_9699) aux_sym_3679
  refine ⟨S', e, e₁, ?_⟩
  rw [hkp]
  exact hq (fun p _ c => AuxNs124 c (finsetSumDef_40 (AuxNs5013.aux_sym_36 (R.J p.1)) (Λ (R.J p.1)))) (aux_sym_5309.mono fun _ h => h.exact)

end aux_sym_4249.AuxNs4096
