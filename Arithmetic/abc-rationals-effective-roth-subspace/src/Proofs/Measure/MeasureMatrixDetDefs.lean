module

public import Proofs.Measure.MeasureFilterNnreal4
import Proofs.Measure.MeasureEventuallyFilterEq2
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.Topology.ZmodEventuallyFilter
import Proofs.Topology.TendstoEventuallyNhdsLe7

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020 AuxNs2799
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
structure AuxNs4071 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_6683) (α γ : σ) (w : σ × Fin R.n → ℝ≥0) (k : ℕ)
    (N : Fin k → ℤ) (a : ℝ≥0) where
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

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
  {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem aux_lem_3381 (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) : ∃ g : aux_sym_7646, (u = 0 → g = 1) ∧
      ∀ δ, R.AuxNs2649 (g • Z δ) (Function.update Z α (Z α + (fun _ => u : auxDef_283) • Z γ) δ) := by
  by_cases hu : u = 0
  · refine ⟨1, fun _ => rfl, fun δ => ?_⟩
    have aux_sym_1626 : Z α + (fun _ => u : auxDef_283) • Z γ = Z α := by
      funext i ω
      simp [hu]
    rw [aux_sym_1626, Function.update_eq_self, one_smul]
    exact .aux_sym_169 _
  · have small : R.AuxNs1162 (fun i ω => u * Z γ i ω) fun i => |(u : ℝ)| * Real.exp (z α i) / R.J i := by
      refine (aux_sym_5944.aux_sym_10048 γ).aux_sym_277.mono' (.of_forall fun _ => measureReal_nonneg) ?_
      filter_upwards [hz, AuxNs6363.tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi aux_sym_5952
      refine measureReal_mono fun ω (hω : _ < _) => lt_of_le_of_lt (b := Real.exp (z α i) / R.J i) ?_ ?_
      · rwa [le_div_iff₀ aux_sym_5952, ← Real.exp_log aux_sym_5952, ← Real.exp_add, Real.exp_le_exp]
      · rwa [Int.cast_mul, abs_mul, mul_div_assoc, mul_lt_mul_iff_right₀ (abs_pos.2 (Int.cast_ne_zero.2 hu))] at hω
    obtain ⟨aux_sym_662, law⟩ := AuxNs6363.of_exp_lem_6 aux_sym_5944 α (fun _ x => u * x γ)
      (fun _ _ _ h => congrArg (u * ·) (h γ aux_sym_8036.symm)) ⟨_, small⟩
    obtain ⟨g, hg⟩ := AuxNs6363.aux_exists_lem_200 aux_sym_5944.1 aux_sym_662.1 law
    exact ⟨g, fun h => absurd h hu, hg⟩

theorem nonempty_of_eventually_filter_lem (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w) (hN : Function.Injective N) (a) :
    Nonempty (S.AuxNs4071 Z α γ w k N a) := by
  choose g aux_sym_5029 fld_1491 using fun v => aux_lem_3381 aux_sym_5944 aux_sym_8036 hz (N v)
  obtain ⟨y, rep, least⟩ := S.aux_lem_9785 (S.K Z w)
  obtain ⟨aux_sym_9820, aux_sym_2317, height, -, aux_sym_5829⟩ := rep.aux_decl_133 a
  let D : ℕ → aux_sym_10033.AuxStruct29 S.A.M k := fun i =>
    { g := fun v => aux_sym_9362 ℚ (aux_sym_118 (N v))
      det := fun v => by simp [aux_sym_9362, Matrix.det_fin_two]
      aux_sym_6434 := fun v v' h => by simpa [aux_sym_9362] using hN.ne h.symm
      z := fun v => g v i • aux_sym_9820 i
      R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
      int := fun v => AuxNs2793.aux_lem_1490 (aux_sym_5829 i) (g v i) }
  let E : ℕ → aux_sym_279.AuxNs3693 S.A k := fun i =>
    { D i with
      aux_sym_9587 := fun v => aux_sym_118 (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => (aux_sym_2317.1.fin i).aux_sym_192 (g v i)
      H := Finset.univ.sup fun v => aux_sym_109 (aux_sym_118 (N v))
      bound := fun v => Finset.le_sup (f := fun v => aux_sym_109 (aux_sym_118 (N v))) (Finset.mem_univ v) }
  exact ⟨⟨g, aux_sym_5029, fld_1491, aux_sym_9820, aux_sym_2317, height.trans_eq least, E, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, _,
    fun _ => rfl⟩⟩

namespace AuxNs4071
variable {S} (F : S.AuxNs4071 Z α γ w k N a)

private theorem aux_lem_3836 (v : Fin k) : S.aux_sym_96 (fun i => (F.E i).z v) (F.g v • S.aux_decl_133 a (S.K Z w)).1 := by
  simp only [F.z]
  exact (F.rep.aux_sym_192 (F.g v)).1

private theorem aux_sym_4169 : AuxNs1832 S F.E N F.H (k * (2 * a + 1)) where
  aux_sym_9587 := F.aux_sym_9587
  adm v := (F.aux_lem_3836 v).1
  range := (aux_le_lem_28 S (2 * a)).mono fun i hi => by
    simp only [aux_sym_10033.AuxStruct29.aux_sym_5734, F.range, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul, NNReal.coe_mul,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, mul_assoc (k : ℝ)] at hi ⊢
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)
  aux_sym_7207 := F.aux_sym_7207

private theorem aux_lem_12611 (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ) {E} (hE : R.aux_sym_7357 Z E) (v : Fin k) :
    S.aux_sym_22 (F.g v • S.K Z w) (zmodDef_165 S E α γ w (N v)) := by
  rw [S.aux_sym_9002 Z _ w fun δ => ⟨_, aux_sym_5944.aux_sym_10048 δ⟩]
  exact S.aux_lem_29677 (fun δ => ⟨_, (aux_sym_5944.smul (F.g v)).aux_sym_10048 δ⟩)
    ((zmod_lem_58 hE aux_sym_8036 (N v)).aux_lem_31228 fun δ => (F.fld_1491 v δ).symm) w

private theorem tendsto_nhds_lem_90 (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ) {E} (hE : R.aux_sym_7357 Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.auxDef_6224 p.2 ((F.E p.1).z v)) (zmodDef_165 S E α γ w (N v) p)) / S.lam p.1) R.filterComapDef
      (𝓝 (k * dist (S.K Z w) (S.aux_decl_133 a (S.K Z w)))) := by
  have aux_sym_805 : ∀ v, Tendsto (fun p => dist (S.A.auxDef_6224 p.2 ((F.E p.1).z v)) (zmodDef_165 S E α γ w (N v) p) / S.lam p.1)
      R.filterComapDef (𝓝 (dist (S.K Z w) (S.aux_decl_133 a (S.K Z w)))) := fun v =>
    ((S.aux_decl_135.dist_eq_lem_145 (F.g v) _ _).trans (dist_comm _ _)) ▸
      (aux_lem_22726 (F.aux_lem_3836 v)).tendsto_nhds_lem_268 (F.aux_lem_12611 aux_sym_5944 aux_sym_8036 hE v)
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => aux_sym_805 v

private theorem tendsto_nhds_lem_77 : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, aux_sym_10020.aux_sym_2804 (S.A.auxDef_6224 p.2 ((F.E p.1).z v))) / S.lam p.1) R.filterComapDef (𝓝 (k * aux_sym_2804 (S.aux_decl_133 a (S.K Z w)))) := by
  have aux_sym_805 : ∀ v, Tendsto (fun p : ℕ × Nat.Primes => aux_sym_10020.aux_sym_2804 (S.A.auxDef_6224 p.2 ((F.E p.1).z v)) / S.lam p.1)
      R.filterComapDef (𝓝 (aux_sym_2804 (S.aux_decl_133 a (S.K Z w)))) := fun v => by
    rw [aux_sym_2804, ← S.aux_decl_135.dist_eq_lem_145 (F.g v), S.aux_decl_135.aux_sym_9332]
    exact (aux_lem_22726 (F.aux_lem_3836 v)).tendsto_nhds_lem_254
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => aux_sym_805 v
end AuxNs4071

theorem of_eventually_filter_lem_19 (hn : 0 < R.n) (F : S.AuxNs4071 Z α γ w k N a)
    (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : auxDef_283) (h₁ : R.AuxNs408 s₁) (h₂ : R.AuxNs408 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ aux_sym_10856, R.AuxNs131 (s₂ • Z α + s₁ • Z γ) aux_sym_10856) :
    let z₀ := S.K Z w
    let aux_sym_4070 := dist z₀ (S.aux_decl_133 a z₀)
    let m := aux_sym_127 R.n S.κ (fun j => w (α, j)) - aux_sym_127 R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.aux_sym_96 y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).aux_sym_347 (aux_sym_154 (s₁ i, s₂ i)) ∧ aux_sym_10033.AuxNs2652 (y i) (F.E i).aux_sym_5734) ∧
      k * aux_sym_2804 z₀ ^ 2 - m - k * aux_sym_4070 * aux_sym_2804 z₀ ≤ aux_sym_2804 x * aux_sym_2804 z₀ ∧ aux_sym_2804 x ≤ k * aux_sym_2804 z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤ aux_sym_4070 + √(2 * m / k) := by
  intro z₀ aux_sym_4070 m
  have unit := hs.mono fun _ hi => hi.1
  have aux_sym_425 := AuxStruct239.AuxStruct302.aux_lem_28384 aux_sym_5944
  obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 aux_sym_5944.1 aux_sym_425.2
  obtain ⟨x, y, rep, fibre⟩ := F.aux_sym_4169.aux_lem_28258 h₁ h₂ hs
  have hx := F.aux_sym_4169.aux_sym_27 hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep (fibre.mono fun _ hi => hi.1)
  have hz : S.aux_sym_22 _ (aux_sym_814 S E α γ w s₁ s₂) := S.aux_lem_29677 (aux_sym_425.aux_sym_4519 aux_sym_8036 h₂ unit hL).1 (hE.aux_sym_4519 aux_sym_8036 h₂ unit) w
  have norm : aux_sym_2804 (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = aux_sym_2804 z₀ := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, AuxNs4291.aux_sym_9005, AuxNs4291.aux_sym_9005]
    exact (S.aux_decl_135.sum_lem_44 (aux_sym_425.aux_sym_4519 aux_sym_8036 h₂ unit hL) w w).trans (S.aux_decl_135.sum_lem_44 aux_sym_425 w w).symm
  have aux_sym_10973 := eventually_dist_le_lem_11 S hN (fun v p => S.A.auxDef_6224 p.2 ((F.E p.1).z v)) (fun v => zmodDef_165 S E α γ w (N v)) s₁ s₂
  obtain ⟨lower, aux_sym_3679⟩ := aux_lem_12 hk hx hz (aux_sym_10973.mono fun _ hp => hp.1) (F.tendsto_nhds_lem_90 aux_sym_5944 aux_sym_8036 hE)
    (by simpa only [← sub_div] using (tendsto_nhds_lem_223 S fun j => w (α, j)).sub (tendsto_nhds_lem_223 S fun j => w (γ, j)))
    (aux_le_lem_7685 S w hE aux_sym_8036 hN h₂ unit) (eventually_le_of_filter_lem S w hn hE aux_sym_8036 hN hw h₂ unit)
  refine ⟨x, y, rep, fibre, ?_, ?_, aux_sym_3679⟩
  · rw [← norm]
    exact lower.trans (le_of_abs_le (AuxNs4291.aux_le_lem_2748 _ _))
  · refine le_trans (le_of_tendsto_of_tendsto hx.tendsto_nhds_lem_254 F.tendsto_nhds_lem_77 (aux_sym_10973.mono fun p hp => ?_))
      (mul_le_mul_of_nonneg_left (S.aux_sym_5230 a z₀) (Nat.cast_nonneg k))
    exact div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _)
end AuxStruct10

end aux_sym_4249.AuxNs1028
