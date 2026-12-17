module

public import Proofs.Measure.MeasureMatrixTendstoLe2
public import Proofs.Measure.MeasureZmodPrime40
public import Proofs.Measure.MeasureEventuallyFilterEq2
import Proofs.Measure.MeasureTendstoEventuallyLe2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
theorem zmod_lem_88 {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.aux_sym_7570 (y v)) :
    S.aux_sym_7087 (fun p => S.A.auxDef_6224 p.2 (S.aux_sym_9805 (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      aux_decl_254 (K := AlgebraicClosure (ZMod p.2)) p.2 (aux_sym_5246 _) (fun v => S.A.auxDef_6224 p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine of_eventually_dist_lem ((eventually_filter_le_lem_24 one_le_two fun v => aux_lem_19364 (h v)).2.mono fun p hp => ?_)
  rwa [← aux_eq_lem_3264] at hp
theorem zmod_eventually_le_of_log_lem {Z : Fin 2 → auxDef_6683} {z} (aux_sym_5944 : R.AuxNs212 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) :
    ∃ (q l₁ l₂ : ℕ → ℕ) (E : _), R.aux_sym_7357 Z E ∧
      (∀ᶠ i in (R.U : Filter ℕ), l₁ i ≠ l₂ i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
        (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) ∧
      (∀ᶠ p in R.filterComapDef, Indep (fun ω α => E p α ω) (aux_sym_1256.aux_sym_352 (aux_sym_5312 (q p.1) (l₁ p.1)) (aux_sym_5312 (q p.1) (l₂ p.1)))) ∧
      S.aux_sym_7087 (fun p => aux_decl_254 (K := AlgebraicClosure (ZMod p.2)) p.2 (aux_sym_5246 _)
          (fun v => aux_sym_10578 (S.ζ p) (E p) v ⊞₂ aux_decl_311 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
          (0 : AlgebraicClosure (ZMod p.2)))
        (fun p => aux_decl_254 (K := AlgebraicClosure (ZMod p.2)) p.2 (aux_sym_5246 _) (aux_sym_10578 (S.ζ p) (E p))
          (0 : AlgebraicClosure (ZMod p.2)) ⊞₂ nnrealDef_88 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) := by
  obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 aux_sym_5944.1 aux_sym_5944.aux_lem_17768
  obtain ⟨I, hI⟩ := hE.aux_lem_24768
  have adm : ∀ v, S.aux_sym_7570 (S.rep (S.aux_sym_364 Z v)) := fun v => (S.aux_lem_28598 _).1
  choose I' hI' using fun v i => ((adm v).fin i).aux_lem_3492
  choose q odd hq using fun i => aux_le_lem_5389 (R.J i * (2 * R.P₀ i) ^ R.n)
  choose l₁ l₂ hl hd using fun i => aux_lem_24768 (q i) (I i ∪ Finset.univ.biUnion fun v => I' v i)
  replace hq : ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
      (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3 := by
    filter_upwards [AuxNs6363.tendsto_filter_lem_9.eventually_gt_atTop 0] with i h
    have : 0 < R.P₀ i := Nat.ceil_pos.2 (by positivity)
    exact hq i (by positivity)
  have aux_sym_5355 : S.AuxNs462 q l₁ l₂ (11 * R.n + 2) := by
    refine ⟨by positivity, ?_⟩
    filter_upwards [hq, AuxNs6363.aux_sym_1894 (hq.mono fun i h => h.2.2), S.eventually_filter_le_lem_94] with i h lq ⟨aux_sym_5952, _⟩
    exact ⟨h.1, odd i, hl i, lq.trans (by gcongr)⟩
  refine ⟨q, l₁, l₂, E, hE, hq.mono fun i h => ⟨hl i, h.2⟩, hI.mono fun p hp => ?_,
    aux_sym_5355.aux_sym_162 adm hd (fun i v => hI' v i _ ?_) (S.of_eventually_filter_lem_44 aux_sym_5944 hz hE)⟩
  · exact aux_sym_1256.of_finset_lem_76 hp aux_lem_1273 ((hd p.1).mono_left Finset.subset_union_left)
  · exact (Finset.subset_biUnion_of_mem (fun v => I' v i) (Finset.mem_univ v)).trans Finset.subset_union_right

theorem zmod_tendsto_of_eventually_lem {Z : Fin 2 → auxDef_6683} {z} (aux_sym_5944 : R.AuxNs212 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.aux_sym_7357 Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => aux_sym_10020.aux_sym_2804 (aux_decl_254 (K := AlgebraicClosure (ZMod p.2)) p.2 (aux_sym_5246 _)
        (aux_sym_10578 (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.filterComapDef
      (𝓝 (S.aux_sym_8373 (S.aux_decl_135.ζ 1 (Z 0)) (S.aux_decl_135.ζ 1 (Z 0 + Z 1)) (S.aux_decl_135.ζ 1 (Z 1)))) := by
  have rep := fun v => S.aux_lem_28598 (S.aux_sym_364 Z v)
  have lim := (S.tendsto_nhds_lem_225 (rep 0) (rep 1) (rep 2)).comp R.tendsto_filter_lem_3
  have aux_sym_10973 : S.aux_sym_7087 (fun p => zmodDef_288 S.A p.2 fun v => S.A.auxDef_6224 p.2 (S.rep (S.aux_sym_364 Z v) p.1))
      fun p => zmodDef_288 S.A p.2 (aux_sym_10578 (S.ζ p) (E p)) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      rw [one_mul, Real.norm_of_nonneg dist_nonneg]
      exact (dist_sum_le_lem_23 (S.A.res p.2).mass p.2 aux_injective_lem_281 _ _ _).1.trans (le_abs_self _)))
      (IsLittleO.fun_sum (s := Finset.univ) fun v _ => S.of_eventually_filter_lem_44 aux_sym_5944 hz hE v)
  refine ((S.zmod_lem_88 fun v => (rep v).1).trans aux_sym_10973).tendsto_nhds_lem_254 ?_
  simp only [aux_sym_279.aux_eq_lem_7953]
  exact lim

theorem aux_sym_4894 (hn : 0 < R.n) : ∀ (Z : Fin 2 → auxDef_6683) z, R.AuxNs212 Z z → (∀ α, 0 < R.aux_decl_53 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.aux_sym_8373 (S.aux_decl_135.ζ 1 (Z 0)) (S.aux_decl_135.ζ 1 (Z 0 + Z 1)) (S.aux_decl_135.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z aux_sym_5944 _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, aux_sym_3679⟩ := S.zmod_eventually_le_of_log_lem aux_sym_5944 hz
  have e := IsLittleO.tendsto_div_nhds_zero aux_sym_3679
  have N := S.zmod_tendsto_of_eventually_lem aux_sym_5944 hz hE
  have k := S.tendsto_nhds_fld_2.comp R.tendsto_filter_lem_3
  have k₁ := S.tendsto_nhds_fld.comp R.tendsto_filter_lem_3
  have g := R.tendsto_nhds_lem_143.comp R.tendsto_filter_lem_3
  have a := (k.const_mul (R.n : ℝ)).sqrt
  have left := ((k.const_mul 2).sub (k₁.const_mul (3 / 2))).mul_const (R.n : ℝ)
  have right := (a.mul ((((e.add (((k.const_mul (R.n : ℝ)).const_mul 5).sub (N.pow 2)).sqrt)).const_mul 2).const_add
    (2 * √(Real.log 2)))).add (((g.mul a).add g).const_mul 30)
  simp only [zero_add, zero_mul, mul_zero, add_zero] at right
  refine le_of_tendsto_of_tendsto left right ?_
  have aux_sym_2300 := S.aux_le_lem_9878 (by positivity) (AuxNs6363.aux_sym_1894 (hq.mono fun i h => h.2.2))
  filter_upwards [S.aux_sym_9699, hE.1, hi, tendsto_comap.eventually R.eventually_mem_lem_5, R.tendsto_filter_lem_3.eventually
    (hq.and (aux_sym_2300.and ((AuxNs6363.tendsto_filter_lem_9.eventually_ge_atTop 2).and (S.tendsto_filter_lem.eventually_gt_atTop 0))))] with
    p hζ hu hi hw ⟨⟨hl, q₁, _⟩, ⟨f₁, f₂⟩, aux_sym_2033, aux_sym_7933⟩
  have aux_sym_9461 : 0 < R.J p.1 := by linarith
  have P : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by
    gcongr
    exact_mod_cast (R.aux_lem_5941 hw (by linarith)).2.2.2
  have aux_sym_918 : (1 : ℝ) ≤ ((p.2 : ℕ) : ℝ) ^ R.n := one_le_pow₀ (by exact_mod_cast p.2.2.one_le)
  have aux_sym_1492 : 2 ≤ q p.1 := by
    have : (2 : ℝ) ≤ q p.1 := le_trans (by nlinarith) q₁
    exact_mod_cast this
  have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' aux_sym_9461]
    exact le_trans (by gcongr) q₁
  have one := Real.le_sqrt_of_sq_le (of_zmod_lem_226 hζ hu)
  refine log_le_lem_670 aux_sym_7933 f₁ f₂ (log_le_of_zmod_dist_lem hζ hu aux_sym_1492 hl hi hε (one_div_le_one_div_of_le two_pos aux_sym_2033) ?_)
  refine (dist_triangle _ _ _).trans (add_le_add le_rfl ((dist_lem_19 _ _ _ _).trans ?_))
  rwa [dist_self, add_zero]
end AuxStruct10

end aux_sym_4249.AuxNs1028
