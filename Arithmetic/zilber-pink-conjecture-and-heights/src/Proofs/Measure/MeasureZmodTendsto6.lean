module
public import Proofs.Measure.MeasureMatrixTendstoLe9
public import Proofs.Measure.MeasureMatrixZmod33
public import Proofs.Measure.MeasureEventuallyFilterEq5
import Proofs.Measure.MeasureTendstoEventuallyLe12

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
private theorem aux_lem_695 {w w' : Fin 3 → S.aux_sym_122} (h : ∀ v, S.aux_sym_7087 (w v) (w' v)) :
    S.aux_sym_7087 (fun p => zmodDef_288 S.A p.2 (w · p)) fun p => zmodDef_288 S.A p.2 (w' · p) := by
  refine IsBigO.trans_isLittleO (g := fun p => ∑ v, dist (w v p) (w' v p)) (.of_bound' (.of_forall fun p => ?_))
    (IsLittleO.sum (s := Finset.univ) fun v _ => h v)
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)]
  exact (dist_sum_le_lem_23 (S.A.res p.2).mass p.2 aux_injective_lem_281 (w · p) (w' · p) _).1

theorem zmod_lem_88 {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.aux_sym_7570 (y v)) :
    S.aux_sym_7087 (fun p => S.A.auxDef_6224 p.2 (S.aux_sym_9805 (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      aux_decl_254 (K := AlgebraicClosure (ZMod p.2)) p.2 (aux_sym_5246 _) (fun v => S.A.auxDef_6224 p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine of_eventually_dist_lem (((eventually_filter_le_lem_24 (k := 1) (by norm_num) fun v => aux_lem_19364 (h v)).2).mono fun p hp => ?_)
  convert hp using 3
  exact aux_eq_lem_3264 fun v => y v p.1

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
  obtain ⟨aux_sym_6392, hIE⟩ := hE.aux_lem_24768
  choose q odd hq using fun i => aux_le_lem_5389 (R.J i * (2 * R.P₀ i) ^ R.n)
  choose Iy h_step_13914 using fun v i => ((S.aux_lem_28598 (S.aux_sym_364 Z v)).1.fin i).aux_lem_3492
  let I i := aux_sym_6392 i ∪ Finset.univ.biUnion fun v => Iy v i
  choose l₁ l₂ aux_sym_8036 hd using fun i => aux_lem_24768 (q i) (I i)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i * (2 * R.P₀ i) ^ R.n :=
    (R.tendsto_filter_lem_9.eventually_gt_atTop 0).mono fun i h =>
      mul_pos h (pow_pos (mul_pos two_pos (Nat.cast_pos.2 (Nat.ceil_pos.2 (pow_pos h 10)))) _)
  have hq' := pos.mono fun i h => hq i h
  have mod : S.AuxNs462 q l₁ l₂ (11 * R.n + 2) := ⟨by positivity, by
    filter_upwards [hq', AuxNs6363.aux_sym_1894 (hq'.mono fun i h => h.2.2), S.eventually_filter_le_lem_94] with i h hl aux_sym_6910
    exact ⟨h.1, odd i, aux_sym_8036 i, hl.trans (mul_le_mul_of_nonneg_left aux_sym_6910.1 (by positivity))⟩⟩
  refine ⟨q, l₁, l₂, E, hE, hq'.mono fun i h => ⟨aux_sym_8036 i, h.2⟩, ?_, ?_⟩
  · filter_upwards [hIE] with p hp
    exact aux_sym_1256.of_finset_lem_76 hp aux_lem_1273
      ((hd p.1).mono_left Finset.subset_union_left)
  · exact mod.aux_sym_162 (y := fun v => S.rep (S.aux_sym_364 Z v)) (fun v => (S.aux_lem_28598 _).1) hd
      (fun i v => h_step_13914 v i (I i) ((Finset.subset_biUnion_of_mem (fun v => Iy v i) (Finset.mem_univ v)).trans
        Finset.subset_union_right))
      fun v => S.of_eventually_filter_lem_44 aux_sym_5944 hz hE v

theorem zmod_tendsto_of_eventually_lem {Z : Fin 2 → auxDef_6683} {z} (aux_sym_5944 : R.AuxNs212 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.aux_sym_7357 Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => aux_sym_10020.aux_sym_2804 (aux_decl_254 (K := AlgebraicClosure (ZMod p.2)) p.2 (aux_sym_5246 _)
        (aux_sym_10578 (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.filterComapDef
      (𝓝 (S.aux_sym_8373 (S.aux_decl_135.ζ 1 (Z 0)) (S.aux_decl_135.ζ 1 (Z 0 + Z 1)) (S.aux_decl_135.ζ 1 (Z 1)))) := by
  have rep := fun v => S.aux_lem_28598 (S.aux_sym_364 Z v)
  have lim : Tendsto (fun p : ℕ × Nat.Primes => aux_sym_10020.aux_sym_2804 (S.A.auxDef_6224 p.2 (S.aux_sym_9805 (S.rep (S.aux_sym_364 Z 0) p.1)
      (S.rep (S.aux_sym_364 Z 1) p.1) (S.rep (S.aux_sym_364 Z 2) p.1))) / S.lam p.1) R.filterComapDef
      (𝓝 (S.aux_sym_8373 (S.aux_sym_364 Z 0) (S.aux_sym_364 Z 1) (S.aux_sym_364 Z 2))) :=
    ((S.tendsto_nhds_lem_225 (rep 0) (rep 1) (rep 2)).comp R.tendsto_filter_lem_3).congr fun p => by
      simp only [Function.comp_apply, aux_sym_279.aux_eq_lem_7953]
  exact ((S.zmod_lem_88 (y := fun v => S.rep (S.aux_sym_364 Z v)) fun v => (rep v).1).trans
    (S.aux_lem_695 fun v => S.of_eventually_filter_lem_44 aux_sym_5944 hz hE v)).tendsto_nhds_lem_254 lim

theorem aux_sym_4894 (hn : 0 < R.n) : ∀ (Z : Fin 2 → auxDef_6683) z, R.AuxNs212 Z z → (∀ α, 0 < R.aux_decl_53 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.aux_sym_8373 (S.aux_decl_135.ζ 1 (Z 0)) (S.aux_decl_135.ζ 1 (Z 0 + Z 1)) (S.aux_decl_135.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z aux_sym_5944 _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, aux_sym_3679⟩ := S.zmod_eventually_le_of_log_lem aux_sym_5944 hz
  set h0 : S.aux_sym_122 := fun p => aux_decl_254 (K := AlgebraicClosure (ZMod p.2)) p.2 (aux_sym_5246 _) (aux_sym_10578 (S.ζ p) (E p))
    (0 : AlgebraicClosure (ZMod p.2))
  set fs : S.aux_sym_122 := fun p => nnrealDef_88 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)
  set e : ℕ × Nat.Primes → ℝ := fun p => dist (aux_decl_254 (K := AlgebraicClosure (ZMod p.2)) p.2 (aux_sym_5246 _)
    (fun v => aux_sym_10578 (S.ζ p) (E p) v ⊞₂ aux_decl_311 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
    (0 : AlgebraicClosure (ZMod p.2))) (h0 p ⊞₂ fs p)
  set N : ℕ × Nat.Primes → ℝ := fun p => aux_sym_10020.aux_sym_2804 (h0 p)
  set g : ℕ × Nat.Primes → ℝ := fun p => √(1 / R.aux_decl_268 p.1)
  set k : ℕ × Nat.Primes → ℝ := fun p => S.aux_sym_4428 p.1 / (S.lam p.1 : ℝ) ^ 2
  have aux_sym_7269 := R.tendsto_filter_lem_3.eventually ((hq.and (R.tendsto_filter_lem_9.eventually_ge_atTop 2)).and
    ((S.aux_le_lem_9878 (by positivity) (AuxNs6363.aux_sym_1894 (hq.mono fun i h => h.2.2))).and
      (S.tendsto_filter_lem.eventually_gt_atTop 0)))
  have ev : ∀ᶠ p in R.filterComapDef, (2 * k p - 3 / 2 * (S.aux_sym_10812 p.1 / S.lam p.1)) * R.n ≤ √(R.n * k p) *
      (2 * √(Real.log 2) + 2 * (e p / S.lam p.1 + √(5 * (R.n * k p) - (N p / S.lam p.1) ^ 2))) +
      30 * (g p * √(R.n * k p) + g p) := by
    filter_upwards [S.aux_sym_9699, hE.1, hi, aux_sym_7269, tendsto_comap.eventually R.eventually_mem_lem_5]
      with p hζ hu hind ⟨⟨⟨aux_sym_8036, h_step_24601, _⟩, aux_sym_4350⟩, ⟨aux_sym_4002, fL⟩, lp⟩ aux_sym_3054
    have aux_sym_9569 := (R.aux_lem_5941 aux_sym_3054 (by linarith)).2.2.2
    have pow : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by gcongr; exact_mod_cast aux_sym_9569
    have one : (1 : ℝ) ≤ (2 * R.P₀ p.1) ^ R.n :=
      one_le_pow₀ (by exact_mod_cast (p.2.2.two_le.trans aux_sym_9569).trans' (by norm_num))
    have aux_sym_5010 : 2 ≤ q p.1 := by exact_mod_cast aux_sym_4350.trans ((le_mul_of_one_le_right (by linarith) one).trans h_step_24601)
    have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
      nlinarith
    have key := log_le_of_zmod_dist_lem hζ hu aux_sym_5010 aux_sym_8036 hind hε (one_div_le_one_div_of_le (by norm_num) aux_sym_4350) le_rfl
    have hP := of_zmod_lem_226 hζ hu
    dsimp only at hP
    have aux_sym_8652 := log_le_lem_670 (l := ((S.lam p.1 : ℝ≥0) : ℝ)) (e := e p) (N := N p) (by exact_mod_cast lp) aux_sym_4002 fL
      (key.trans (by
        gcongr
        calc _ ≤ e p + dist (h0 p ⊞₂ fs p) (aux_decl_421 (S.ζ p) (E p) ⊞₂ fs p) := dist_triangle _ _ _
          _ ≤ e p + dist (h0 p) (aux_decl_421 (S.ζ p) (E p)) := by
            gcongr
            exact (dist_lem_19 _ _ _ _).trans_eq (by rw [dist_self, add_zero])
          _ ≤ _ := by gcongr; exact (le_abs_self _).trans (Real.abs_le_sqrt hP)))
    simpa only [NNReal.coe_natCast] using aux_sym_8652
  have kl : Tendsto k R.filterComapDef (𝓝 S.κ) := S.tendsto_nhds_fld_2.comp R.tendsto_filter_lem_3
  have aux_sym_8265 : Tendsto g R.filterComapDef (𝓝 0) := R.tendsto_nhds_lem_143.comp R.tendsto_filter_lem_3
  have sq := (kl.const_mul (R.n : ℝ)).sqrt
  have lhs := ((kl.const_mul 2).sub ((S.tendsto_nhds_fld.comp R.tendsto_filter_lem_3).const_mul (3 / 2))).mul_const (R.n : ℝ)
  have rhs := (sq.mul ((tendsto_const_nhds (x := 2 * √(Real.log 2))).add ((aux_sym_3679.tendsto_div_nhds_zero.add
    ((((kl.const_mul (R.n : ℝ)).const_mul 5).sub ((S.zmod_tendsto_of_eventually_lem aux_sym_5944 hz hE).pow 2)).sqrt)).const_mul 2))).add
    (((aux_sym_8265.mul sq).add aux_sym_8265).const_mul 30)
  simpa only [zero_add, zero_mul, add_zero, mul_zero] using le_of_tendsto_of_tendsto lhs rhs ev
end AuxStruct10

end aux_sym_4249.AuxNs1028
