module
public import Proofs.Topology.ZmodPrimeFilter
public import Proofs.Measure.MeasureTendstoEventuallyDefs2
public import Proofs.Measure.MeasurePrimeFilterMem
public import Proofs.Measure.MeasureEventuallyFilterLe11
public import Proofs.Measure.MeasurableMeasureZmod7
import Proofs.Topology.ZmodTendstoEventually
import Proofs.Topology.ZmodPrimeTendstoEq2
import Proofs.Topology.ZmodPrimeTendstoLe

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
        (∀ᶠ p in R.filterComapDef, q p _ (ζ p)) → ∀ᶠ p in R.filterComapDef, q p _ (S'.ζ p) :=
  ⟨{ S with
      aux_sym_4428 := aux_sym_4428
      aux_sym_10812 := aux_sym_10812
      tendsto_nhds_fld_2 := lim
      tendsto_nhds_fld := h_step_32661
      ζ := ζ
      aux_sym_9699 := zeta
      aux_sym_3671 := fun _ _ _ k _ aux_sym_8036 ha hε => AuxNs3623.eventually_of_tendsto_nhds_lem_2 lim aux_sym_3679 k aux_sym_8036 ha hε
      lift := fun z hz j => by
        obtain ⟨L, y, E, size, adm, height, hat, red⟩ := S.lift z hz j
        exact ⟨L, y, E, size, adm, height, hat, AuxNs3623.dist_of_zmod_eventually_lem aux_sym_3679 hat.1 red⟩ },
    rfl, rfl, rfl, fun _ h => h⟩

theorem eventually_eq_lem_31 {A : aux_sym_279} (d : AuxNs273 A) {C} (hA : d.aux_decl_646 C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : AuxNs6363) : ∃ S : AuxStruct10 R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.filterComapDef, AuxNs124 (S.ζ p) (S.aux_sym_4428 p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, both, hκ, hκ₁⟩ := AuxNs3623.tendsto_eventually_le_lem (aux_lem_16226 d hA) R.n h0 h1
  have hT := both.mono fun _ h => h.1
  have aux_sym_9646 := R.aux_sym_5952.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  let S : AuxStruct10 R := {
    A := A
    d := d
    c₀ := C
    hA := hA
    lam := fun i => aux_sym_7722 b (R.J i)
    aux_sym_9372 := tendsto_nat_ceil_atTop.comp ((tendsto_log_lem (by omega)).comp R.aux_sym_5952)
    aux_sym_6560 := aux_sym_9646.mono fun i ht => (le_self_pow₀ (by linarith) (by omega)).trans aux_le_lem_9632
    aux_sym_1290 := by
      filter_upwards [aux_sym_9646, R.aux_sym_5952.eventually (eventually_filter_le_lem_100 (b + 1) (by norm_num : (0 : ℝ) < 1 / 20))]
        with i ht le using (log_le_lem_123 ht).trans le
    κ := (1 - θ ^ 2) / 2
    κ₁ := 1 - θ
    fld_2002 := by nlinarith
    aux_sym_4428 := fun i => aux_sym_10288 (R.J i) (Λ (R.J i))
    aux_sym_10812 := fun i => aux_sym_4666 (R.J i) (Λ (R.J i))
    tendsto_nhds_fld_2 := hκ.comp R.tendsto_filter_lem_9
    tendsto_nhds_fld := hκ₁.comp R.tendsto_filter_lem_9
    ζ := fun p => ζ (R.J p.1) p.2
    aux_sym_9699 := eventually_of_filter_lem_3 hT
    aux_sym_3671 := fun _ _ _ k _ aux_sym_8036 ha hε => eventually_of_tendsto_nhds_lem hT hκ k aux_sym_8036 ha hε
    lift := fun _ hz j => aux_lem_477 hA hb hT hκ hz j }
  have lim := AuxNs3623.tendsto_nhds_of_eventually_lem_8 (g := fun J => finsetSumDef_40 (aux_sym_36 J) (Λ J)) 2 (fun _ => sq_nonneg _) hκ
    (hT.mono fun _ h => AuxNs3623.sum_le_lem_170 (aux_lem_23256 h.aux_sym_9646).1 (aux_lem_23256 h.aux_sym_9646).2 fun l hl => (h.mem l hl).1)
  have h_step_32661 := AuxNs3623.tendsto_nhds_of_eventually_lem_8 (g := fun J => finsetSumDef_33 (aux_sym_36 J) (Λ J)) 1 (fun _ => Nat.cast_nonneg _) hκ₁
    (hT.mono fun _ h => by
      simpa only [pow_one] using
        AuxNs3623.sum_le_lem_208 (aux_lem_23256 h.aux_sym_9646).1 (aux_lem_23256 h.aux_sym_9646).2 fun l hl => (h.mem l hl).1)
  have aux_sym_5309 : ∀ᶠ p in R.filterComapDef, AuxNs3623.AuxNs5031 (aux_sym_36 (R.J p.1)) (Λ (R.J p.1)) (aux_sym_7722 b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [eventually_le_lem_42, R.tendsto_filter_lem_3.eventually (aux_sym_6637 both)] with p aux_sym_3054 h using h.2 p.2 aux_sym_3054.1 aux_sym_3054.2
  have small := (tendsto_nhds_lem_144.const_mul √(2 * R.n)).comp (R.tendsto_filter_lem_9.comp R.tendsto_filter_lem_3)
  rw [mul_zero] at small
  obtain ⟨S', e, e₁, aux_sym_4428, keep⟩ := eventually_eq_of_zmod_tendsto_lem S (fun i => finsetSumDef_40 (aux_sym_36 (R.J i)) (Λ (R.J i)))
    (fun i => finsetSumDef_33 (aux_sym_36 (R.J i)) (Λ (R.J i))) (fun p => ζ' (R.J p.1) p.2) (lim.comp R.tendsto_filter_lem_9)
    (h_step_32661.comp R.tendsto_filter_lem_9) (aux_sym_5309.mono fun _ h => h.aux_sym_9699) fun ε hε => by
      filter_upwards [aux_sym_5309, small.eventually_le_const hε] with p h le σ _ _ E a hE
      exact (h.aux_sym_3679 E a hE).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (by positivity)) (Nat.cast_nonneg _))
  refine ⟨S', e, e₁, ?_⟩
  rw [aux_sym_4428]
  exact keep (fun p _ ξ => AuxNs124 ξ (finsetSumDef_40 (aux_sym_36 (R.J p.1)) (Λ (R.J p.1)))) (aux_sym_5309.mono fun _ h => h.exact)

end aux_sym_4249.AuxNs4096
