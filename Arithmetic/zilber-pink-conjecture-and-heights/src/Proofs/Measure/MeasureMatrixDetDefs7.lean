module

public import Proofs.Measure.MeasureFilterNnreal4
import Proofs.Measure.MeasureEventuallyFilterEq5
import Proofs.Measure.MeasureFilterDistLe14
import Proofs.Topology.ZmodEventuallyFilter3
import Proofs.Topology.TendstoEventuallyNhdsLe17

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020 AuxNs2799
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
structure AuxNs4071 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_6683) (α γ : σ)
    (w : σ × Fin R.n → ℝ≥0) (k : ℕ) (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → aux_sym_7646
  aux_sym_5029 : ∀ v, N v = 0 → g v = 1
  fld_1491 : ∀ v δ, R.AuxNs2649 (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : auxDef_283) • Z γ) δ)
  aux_sym_9820 : ℕ → S.A.M.F
  rep : S.aux_sym_96 aux_sym_9820 (S.aux_decl_133 a (S.K Z w)).1
  ht : S.ht aux_sym_9820 ≤ S.D (S.K Z w)
  E : ℕ → aux_sym_279.AuxNs3693 S.A k
  aux_sym_9587 : ∀ i v, (E i).aux_sym_9587 v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • aux_sym_9820 i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  aux_sym_7207 : ∀ i, (E i).H = H

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem aux_lem_3381 (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) :
    ∃ g : aux_sym_7646, (u = 0 → g = 1) ∧
      ∀ δ, R.AuxNs2649 (g • Z δ) (Function.update Z α (Z α + (fun _ => u : auxDef_283) • Z γ) δ) := by
  have hb : ∃ C : ℝ, R.AuxNs1162 (fun i ω => u * Z γ i ω) fun i => C * Real.exp (z α i) / R.J i := by
    refine ⟨|(u : ℝ)|, AuxNs6363.AuxNs803.mono' (aux_sym_5944.aux_sym_10048 γ).aux_sym_277
      (.of_forall fun _ => measureReal_nonneg) ?_⟩
    filter_upwards [hz, R.hU (R.aux_sym_5952.eventually_gt_atTop 0)] with i hi aux_sym_5952
    refine measureReal_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq, Int.cast_mul, abs_mul] at hω
    refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ hω) (abs_nonneg (u : ℝ))
    rw [le_div_iff₀ aux_sym_5952, mul_assoc]
    gcongr
    rwa [← Real.exp_log aux_sym_5952, ← Real.exp_add, Real.exp_le_exp]
  obtain ⟨aux_sym_662, aux_sym_1626⟩ := AuxNs6363.of_exp_lem_6 aux_sym_5944 α (fun _ x => u * x γ)
    (fun _ x y h => congrArg (u * ·) (h γ aux_sym_8036.symm)) hb
  obtain ⟨g, hg⟩ := AuxNs6363.aux_exists_lem_200 aux_sym_5944.1 aux_sym_662.1 aux_sym_1626
  refine ⟨if u = 0 then 1 else g, fun h => if_pos h, fun δ => ?_⟩
  split_ifs with h
  · subst h
    convert AuxNs6363.AuxNs2649.aux_sym_169 (Z δ) using 2 <;> funext i ω <;> by_cases hδ : δ = α <;> simp [hδ]
  · exact hg δ
theorem nonempty_of_eventually_filter_lem (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w)
    (hN : Function.Injective N) (a) : Nonempty (S.AuxNs4071 Z α γ w k N a) := by
  choose g aux_sym_5029 fld_1491 using fun v => aux_lem_3381 aux_sym_5944 aux_sym_8036 hz (N v)
  let H := Finset.univ.sup fun v => aux_sym_109 (aux_sym_118 (N v))
  obtain ⟨y, rep, least⟩ := S.aux_lem_9785 (S.K Z w)
  obtain ⟨aux_sym_9820, aux_sym_2317, le, -, aux_sym_5829⟩ := rep.aux_decl_133 a
  exact ⟨{ g, aux_sym_5029, fld_1491, aux_sym_9820, rep := aux_sym_2317, ht := le.trans_eq least
           E := fun i =>
             { g := fun v => aux_sym_9362 ℚ (aux_sym_118 (N v))
               det := fun v => by simp [aux_sym_9362, Matrix.det_fin_two]
               aux_sym_6434 := fun v v' aux_sym_6589 e => aux_sym_6589 (hN (by simp [aux_sym_9362] at e; exact_mod_cast e.symm))
               z := fun v => g v i • aux_sym_9820 i
               R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
               int := fun v => AuxNs2793.aux_lem_1490 (aux_sym_5829 i) _
               aux_sym_9587 := fun v => aux_sym_118 (N v)
               cast := fun _ => rfl
               one := fun _ => by simp [Matrix.det_fin_two]
               fin := fun v => (aux_sym_2317.1.fin i).aux_sym_192 _
               H
               bound := fun v => Finset.le_sup (f := fun v => aux_sym_109 (aux_sym_118 (N v)))
                 (Finset.mem_univ v) }
           aux_sym_9587 := fun _ _ => rfl, z := fun _ _ => rfl, range := fun _ _ => rfl
           H, aux_sym_7207 := fun _ => rfl }⟩
namespace AuxNs4071
variable {S} (F : S.AuxNs4071 Z α γ w k N a)

private theorem aux_lem_3836 (v : Fin k) :
    S.aux_sym_96 (fun i => (F.E i).z v) (F.g v • S.aux_decl_133 a (S.K Z w)).1 := by
  have e : (fun i => (F.E i).z v) = fun i => F.g v i • F.aux_sym_9820 i := funext fun i => F.z i v
  rw [e]
  exact (F.rep.aux_sym_192 (F.g v)).1
private theorem aux_sym_4169 : AuxNs1832 S F.E N F.H (k * (2 * a + 1)) where
  aux_sym_9587 := F.aux_sym_9587
  adm v := (F.aux_lem_3836 v).1
  range := by
    filter_upwards [AuxNs2799.aux_le_lem_28 S (2 * a)] with i hi
    simp only [aux_sym_10033.AuxStruct29.aux_sym_5734, F.range, Fin.sum_const, smul_eq_mul]
    push_cast at hi ⊢
    nlinarith [hi, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  aux_sym_7207 := F.aux_sym_7207
private theorem aux_lem_12611 (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ) {E} (hE : R.aux_sym_7357 Z E) (v : Fin k) :
    S.aux_sym_22 (F.g v • S.K Z w) (zmodDef_165 S E α γ w (N v)) := by
  rw [S.aux_sym_9002 Z (F.g v) w fun δ => ⟨_, aux_sym_5944.aux_sym_10048 δ⟩]
  exact S.aux_lem_29677 (fun δ => ⟨_, (aux_sym_5944.smul (F.g v)).aux_sym_10048 δ⟩)
    ((zmod_lem_58 hE aux_sym_8036 (N v)).aux_lem_31228 fun δ => (F.fld_1491 v δ).symm) w
private theorem tendsto_nhds_lem_83 {f : Fin k → ℕ × Nat.Primes → ℝ} {c : ℝ}
    (h : ∀ v, Tendsto (fun p => f v p / S.lam p.1) R.filterComapDef (𝓝 c)) :
    Tendsto (fun p => (∑ v, f v p) / S.lam p.1) R.filterComapDef (𝓝 (k * c)) := by
  simpa only [Finset.sum_div, Fin.sum_const, nsmul_eq_mul] using
    tendsto_finset_sum Finset.univ fun v _ => h v
private theorem tendsto_nhds_lem_90 (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ) {E} (hE : R.aux_sym_7357 Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.auxDef_6224 p.2 ((F.E p.1).z v)) (zmodDef_165 S E α γ w (N v) p)) /
      S.lam p.1) R.filterComapDef (𝓝 (k * dist (S.K Z w) (S.aux_decl_133 a (S.K Z w)))) := by
  refine tendsto_nhds_lem_83 fun v => ?_
  rw [dist_comm, ← AuxStruct239.dist_eq_lem_145 S.aux_decl_135 (F.g v)]
  exact (S.aux_lem_22726 (F.aux_lem_3836 v)).tendsto_nhds_lem_268 (F.aux_lem_12611 aux_sym_5944 aux_sym_8036 hE v)
private theorem tendsto_nhds_lem_77 : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, aux_sym_10020.aux_sym_2804 (S.A.auxDef_6224 p.2 ((F.E p.1).z v))) / S.lam p.1) R.filterComapDef
      (𝓝 (k * aux_sym_2804 (S.aux_decl_133 a (S.K Z w)))) := by
  refine tendsto_nhds_lem_83 fun v => ?_
  have e := AuxStruct239.dist_eq_lem_145 S.aux_decl_135 (F.g v) (S.aux_decl_133 a (S.K Z w)) 0
  rw [AuxStruct239.aux_sym_9332] at e
  simpa only [e] using (S.aux_lem_22726 (F.aux_lem_3836 v)).tendsto_nhds_lem_254
end AuxNs4071

theorem of_eventually_filter_lem_19 (hn : 0 < R.n) (F : S.AuxNs4071 Z α γ w k N a)
    (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : auxDef_283) (h₁ : R.AuxNs408 s₁)
    (h₂ : R.AuxNs408 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ aux_sym_10856, R.AuxNs131 (s₂ • Z α + s₁ • Z γ) aux_sym_10856) :
    let z₀ := S.K Z w
    let aux_sym_4070 := dist z₀ (S.aux_decl_133 a z₀)
    let m := aux_sym_127 R.n S.κ (fun j => w (α, j)) - aux_sym_127 R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.aux_sym_96 y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).aux_sym_347 (aux_sym_154 (s₁ i, s₂ i)) ∧
        aux_sym_10033.AuxNs2652 (y i) (F.E i).aux_sym_5734) ∧
      k * aux_sym_2804 z₀ ^ 2 - m - k * aux_sym_4070 * aux_sym_2804 z₀ ≤ aux_sym_2804 x * aux_sym_2804 z₀ ∧ aux_sym_2804 x ≤ k * aux_sym_2804 z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤
        aux_sym_4070 + √(2 * m / k) := by
  intro z₀ aux_sym_4070 m
  have unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 := hs.mono fun _ hi => hi.1
  obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 aux_sym_5944.1 aux_sym_5944.aux_lem_17768
  have h_step_42058 := hE.aux_sym_4519 aux_sym_8036 (χ := s₁) h₂ unit
  have sizes : ∀ δ, ∃ h_step_26433, R.AuxNs131 (Function.update Z α (s₂ • Z α + s₁ • Z γ) δ) h_step_26433 :=
    fun δ => by by_cases hδ : δ = α <;> simp [hδ, hL, Exists.intro _ (aux_sym_5944.aux_sym_10048 δ)]
  have hzs := S.aux_lem_29677 sizes h_step_42058 w
  have aux_sym_4301 : aux_sym_2804 (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = aux_sym_2804 z₀ := by
    refine tendsto_nhds_unique hzs.tendsto_nhds_lem_254
      ((S.aux_lem_29677 (fun δ => ⟨_, aux_sym_5944.aux_sym_10048 δ⟩) hE w).tendsto_nhds_lem_254.congr' ?_)
    filter_upwards [S.aux_sym_9699, hE.1, h_step_42058.1] with p zeta aux_sym_4795 point
    rw [eq_of_zmod_nnreal_lem_26 zeta aux_sym_4795 point w]
  obtain ⟨x, y, rep, aux_sym_1626⟩ := F.aux_sym_4169.aux_lem_28258 h₁ h₂ hs
  have red := F.aux_sym_4169.aux_sym_27 hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep
    (aux_sym_1626.mono fun _ hi => hi.1)
  have aux_sym_5639 := AuxNs2799.aux_lem_12 hk red hzs ((eventually_dist_le_lem_11 S hN _ _ s₁ s₂).mono fun _ hp => hp.1)
    (F.tendsto_nhds_lem_90 aux_sym_5944 aux_sym_8036 hE)
    (((tendsto_nhds_lem_223 S _).sub (tendsto_nhds_lem_223 S _)).congr fun p => (sub_div _ _ _).symm)
    (aux_le_lem_7685 S w hE aux_sym_8036 hN h₂ unit) (eventually_le_of_filter_lem S w hn hE aux_sym_8036 hN hw h₂ unit)
  rw [aux_sym_4301] at aux_sym_5639
  refine ⟨x, y, rep, aux_sym_1626, aux_sym_5639.1.trans ((le_abs_self _).trans
    ((AuxNs4291.aux_le_lem_2748 x _).trans_eq (by rw [aux_sym_4301]))), ?_, aux_sym_5639.2⟩
  refine (le_of_tendsto_of_tendsto red.tendsto_nhds_lem_254 F.tendsto_nhds_lem_77
    ((eventually_dist_le_lem_11 S hN _ 0 s₁ s₂).mono fun p hp =>
      div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (S.aux_sym_5230 a _) (Nat.cast_nonneg k))
end AuxStruct10

end aux_sym_4249.AuxNs1028
