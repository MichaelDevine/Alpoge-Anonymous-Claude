module

public import Proofs.Measure.MeasurePolyMatrixEq13
public import Proofs.Measure.MeasurePolyZmodDefs
import Proofs.Polynomial.PolyMatrixAlgHom

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs560
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem dist_lem_17 (x y y' : aux_sym_6424 M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using dist_lem_19 x y x y'

theorem of_nnreal_lem_406 {S : AuxStruct330 M} {y : aux_sym_6424 M} (hy : ∀ a, S.AuxNs99 (y.step a)) {c : ℝ≥0} (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.AuxNs99 ((aux_decl_664 R (c • y)).step a) := by
  rw [aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_10291 hc]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact hy _
  · exact ⟨fun _ => (AuxStruct26.Sub.aux_eq_lem_4588 _).le, fun _ => ⟨(AuxStruct26.Sub.aux_eq_lem_4588 _).le, (AuxStruct26.Sub.aux_eq_lem_4588 _).le⟩⟩

theorem eventually_filter_le_lem_66 (z : aux_sym_6424 M) : ∀ᶠ R : ℕ in atTop, dist z (aux_decl_664 R z) ≤ 1 + √M.aux_sym_127 := by
  have lim := (z.tendsto_nhds_lem_256.comp tendsto_natCast_atTop_atTop).eventually (Metric.closedBall_mem_nhds z one_pos)
  filter_upwards [lim] with R hR
  refine (dist_triangle _ (z.aux_decl_133 R) _).trans (add_le_add (dist_comm z _ ▸ hR) ?_)
  exact (aux_sym_6440.dist_le_lem_299 one_pos _).trans_eq (one_mul _)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem nnreal_le_of_zmod_lem (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = (p : ℝ≥0) ^ e * ω v := ⟨_, rfl⟩
  have h₁ : ((⌊t / 2⌋₊ : ℝ≥0) : ℝ) ≤ (t / 2 : ℝ≥0) := NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  have h₂ : ((t / 2 : ℝ≥0) : ℝ) < (⌊t / 2⌋₊ + 1 : ℝ≥0) := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [wt, ← ht, abs_le]
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith

theorem tendsto_nhds_of_zmod_lem {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, aux_sym_2804 (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (aux_sym_9131 : ∀ e, auxDef_13083 (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((aux_sym_2569 (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (polyCoeffEvalDef_11 (f e) (g e) s)) atTop (𝓝 (aux_sym_3839 C ω • x (zmodNnrealFinsetDef_21 C ω s))) := by
  obtain ⟨aux_sym_10411, val⟩ := tendsto_eventually_lt_of_zmod_lem C ω f g aux_sym_9131
  have coef : Tendsto (fun e => ((p : ℝ≥0) ^ e)⁻¹ * ((aux_sym_2569 (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (aux_sym_3839 C ω)) := by
    refine NNReal.tendsto_coe.1 (aux_sym_10411.congr fun e => ?_)
    obtain ⟨f₀, g₀, h_step_40529, nonneg⟩ := aux_lem_23328 (wt p ω e) (fun v => even_two_mul _) C
    have cast : ((aux_sym_2569 (wt p ω e) C (f e) (g e)).toNat : ℝ) = aux_sym_2569 (wt p ω e) C (f e) (g e) := by
      exact_mod_cast Int.toNat_of_nonneg (nonneg.trans ((aux_sym_9131 e).2 f₀ g₀ h_step_40529.1))
    push_cast
    rw [cast, div_eq_inv_mul]
  rcases (zero_le (a := aux_sym_3839 C ω)).eq_or_lt with zero | pos
  · rw [← zero, aux_sym_10020.nnreal_eq_zero_lem_2, tendsto_iff_dist_tendsto_zero]
    have := (NNReal.tendsto_coe.2 coef).mul_const r
    rw [← zero, NNReal.coe_zero, zero_mul] at this
    exact this.congr fun e => by rw [← hx (polyCoeffEvalDef_11 (f e) (g e) s), ← aux_eq_lem_14871, aux_sym_2804]
  · have := (aux_sym_10020.continuous_lem_7.tendsto (aux_sym_3839 C ω, x (zmodNnrealFinsetDef_21 C ω s))).comp (coef.prodMk_nhds tendsto_const_nhds)
    exact this.congr' ((val pos).mono fun e he => by simp only [he, Function.comp_apply])

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : AuxNs2888 M} {m : ℕ} (hS : S.toAuxStruct56.AuxNs1071 m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → aux_sym_6424 M} (hy : ∀ v ∈ C, ∀ a, S.AuxNs99 ((y (aux_sym_138 p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (aux_sym_138 p v) = ω v) (s : OnePoint (ZMod p))
include hS hy hw

theorem dist_nnreal_le_of_zmod_lem_9 (e : ℕ) {f g : (ZMod p)[X]} (aux_sym_9131 : auxDef_13083 (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => w v • S.aux_sym_1808 v ⊞₂ y v) (aux_sym_138 p s))
      (((aux_sym_2569 (wt p ω e) C f g).toNat : ℝ≥0) • S.aux_sym_1808 (aux_sym_138 p (polyCoeffEvalDef_11 f g s)) ⊞₂
        (p : ℝ≥0) ^ e • aux_sym_10283 p (C.map (aux_sym_138 p)) y (aux_sym_138 p s)) ≤
      C.card * (2 * aux_sym_2804 S.toAuxStruct56.aux_decl_88 + 2 * (1 + √M.aux_sym_127)) := by
  have aux_sym_9284 : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨R, hR⟩ := (((C.map (aux_sym_138 p)).eventually_all).2 fun v _ =>
    eventually_filter_le_lem_66 ((p : ℝ≥0) ^ e • y v)).exists
  obtain ⟨z, hz⟩ : ∃ z : OnePoint K → aux_sym_6424 M, z = fun v => aux_decl_664 R ((p : ℝ≥0) ^ e • y v) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : OnePoint K → ℕ, ∀ v, a (aux_sym_138 p v) = wt p ω e v :=
    ⟨Function.extend (aux_sym_138 p) (wt p ω e) 0, (aux_sym_138 p).injective.extend_apply _ _⟩
  have exact := eq_of_nnreal_lem_266 p hS C aux_sym_9131 (z := z) (z' := fun v => (a v : ℝ≥0) • S.aux_sym_1808 v ⊞₂ z v)
    (fun v _ => ⟨R, hz ▸ aux_lem_6400 R _⟩) (fun v aux_sym_6589 => hz ▸ of_nnreal_lem_406 (hy v aux_sym_6589) aux_sym_9284 R)
    (fun v _ => by rw [ha, wt]) s
  have scale : ∀ x : OnePoint K → aux_sym_6424 M, (p : ℝ≥0) ^ e • aux_sym_10283 p (C.map (aux_sym_138 p)) x (aux_sym_138 p s) =
      aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => (p : ℝ≥0) ^ e • x v) (aux_sym_138 p s) := fun x => by
    rw [← nnreal_of_zmod_finset_lem, (eq_of_zmod_lem_126 p e s).1]
  have aux_sym_3679 : ∀ v ∈ C, dist ((p : ℝ≥0) ^ e • y (aux_sym_138 p v)) (z (aux_sym_138 p v)) ≤ 1 + √M.aux_sym_127 := fun v aux_sym_6589 =>
    hz ▸ hR _ (Finset.mem_map_of_mem _ aux_sym_6589)
  have h₁ := dist_sum_le_lem_6 p (C.map (aux_sym_138 p)) (fun v => (p : ℝ≥0) ^ e • (w v • S.aux_sym_1808 v ⊞₂ y v))
    (fun v => (a v : ℝ≥0) • S.aux_sym_1808 v ⊞₂ z v) (aux_sym_138 p s)
  have h₂ := dist_sum_le_lem_6 p (C.map (aux_sym_138 p)) (fun v => (p : ℝ≥0) ^ e • y v) z (aux_sym_138 p s)
  rw [Finset.sum_map] at h₁ h₂
  replace h₂ := h₂.trans (Finset.sum_le_card_nsmul C _ _ aux_sym_3679)
  replace h₁ := h₁.trans (Finset.sum_le_card_nsmul C _ (2 * aux_sym_2804 S.toAuxStruct56.aux_decl_88 + (1 + √M.aux_sym_127)) fun v aux_sym_6589 => by
    rw [aux_sym_7451, ← mul_smul, hw v aux_sym_6589, ha]
    refine (dist_lem_19 _ _ _ _).trans (add_le_add ?_ (aux_sym_3679 v aux_sym_6589))
    rw [dist_nnreal_fld, ← aux_sym_2804, aux_eq_lem_14956]
    exact mul_le_mul_of_nonneg_right (nnreal_le_of_zmod_lem p ω e v) (aux_sym_6881 _))
  rw [exact, nsmul_eq_mul] at h₁
  rw [scale, scale]
  refine (dist_triangle _ _ _).trans ((add_le_add h₁ (dist_lem_17 _ _ _)).trans ?_)
  rw [nsmul_eq_mul, dist_comm] at h₂
  linarith

theorem aux_lem_13570 : aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => w v • S.aux_sym_1808 v ⊞₂ y v) (aux_sym_138 p s) =
    aux_sym_3839 C ω • S.aux_sym_1808 (aux_sym_138 p (zmodNnrealFinsetDef_21 C ω s)) ⊞₂ aux_sym_10283 p (C.map (aux_sym_138 p)) y (aux_sym_138 p s) := by
  choose f g aux_sym_9131 _ using fun e => aux_lem_23328 (wt p ω e) (fun v => even_two_mul _) C
  have star := tendsto_nhds_of_zmod_lem p (fun l => S.aux_sym_1808 (aux_sym_138 p l)) (fun l => aux_eq_lem_14956 S _) C ω aux_sym_9131 s
  have sum := (continuous_lem_69.tendsto (_, aux_sym_10283 p (C.map (aux_sym_138 p)) y (aux_sym_138 p s))).comp
    (star.prodMk_nhds tendsto_const_nhds)
  have small : Tendsto (fun e : ℕ => ((p : ℝ) ^ e)⁻¹ * (C.card * (2 * aux_sym_2804 S.toAuxStruct56.aux_decl_88 + 2 * (1 + √M.aux_sym_127)))) atTop
      (𝓝 0) := by
    have one : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small))
    sum
  have aux_sym_9284 : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := mul_le_mul_of_nonneg_left (dist_nnreal_le_of_zmod_lem_9 p hS C hy hw s e (aux_sym_9131 e)) (((p : ℝ≥0) ^ e)⁻¹).coe_nonneg
  rw [← aux_sym_10020.dist_eq_of_nnreal_lem, aux_sym_7451, inv_smul_smul₀ aux_sym_9284, inv_smul_smul₀ aux_sym_9284, ← mul_smul, dist_comm] at this
  simpa using this

end aux_sym_4249.aux_sym_1256.AuxNs560
