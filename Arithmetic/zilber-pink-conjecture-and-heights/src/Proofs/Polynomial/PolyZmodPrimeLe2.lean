module
public import Proofs.Measure.MeasurePolyMatrix15
public import Proofs.Measure.MeasurePolyZmodDefs2
import Proofs.Polynomial.PolyMatrixAlgHom7

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs560
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem dist_lem_17 (x y y' : aux_sym_6424 M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using aux_sym_10020.dist_lem_19 x y x y'

theorem of_nnreal_lem_406 {S : AuxStruct330 M} {y : aux_sym_6424 M} (hy : ∀ a, S.AuxNs99 (y.step a)) {c : ℝ≥0}
    (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.AuxNs99 ((aux_decl_664 R (c • y)).step a) := by
  have top : S.AuxNs99 ⊤ := ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  have bot : S.AuxNs99 ⊥ :=
    ⟨fun _ => (AuxStruct26.Sub.aux_eq_lem_4588 _).le, fun _ =>
        ⟨(AuxStruct26.Sub.aux_eq_lem_4588 _).le, (AuxStruct26.Sub.aux_eq_lem_4588 _).le⟩⟩
  simp only [aux_sym_10033.aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525]
  split_ifs
  · exact top
  · rw [aux_sym_6440.aux_sym_10291 hc]
    exact hy _
  · exact bot

theorem eventually_filter_le_lem_66 (z : aux_sym_6424 M) : ∀ᶠ R : ℕ in atTop, dist z (aux_decl_664 R z) ≤
    1 + √M.aux_sym_127 := by
  have aux_sym_3679 := ((aux_sym_6440.tendsto_nhds_lem_256 z).comp tendsto_natCast_atTop_atTop).eventually
      (Metric.ball_mem_nhds z one_pos)
  filter_upwards [aux_sym_3679] with R hR
  have clip : dist z (aux_sym_6440.aux_decl_133 (R : ℝ≥0) z) ≤ 1 := by
    rw [dist_comm]
    exact (Metric.mem_ball.1 hR).le
  have round := aux_sym_6440.dist_le_lem_299 (θ := 0) one_pos (aux_sym_6440.aux_decl_133 (R : ℝ≥0) z)
  rw [one_mul, aux_sym_3844.aux_sym_10508] at round
  exact (dist_triangle _ _ _).trans (add_le_add clip round)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem nnreal_le_of_zmod_lem (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  have lo := NNReal.coe_le_coe.2 (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2))
  have hi := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  have hw : ((wt p ω e v : ℝ≥0) : ℝ) = 2 * ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) := by simp [wt]
  rw [hw, abs_le]
  push_cast at lo hi ⊢
  constructor <;> linarith

theorem tendsto_nhds_of_zmod_lem {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, aux_sym_2804 (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (aux_sym_9131 : ∀ e, auxDef_13083 (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((aux_sym_2569 (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (polyCoeffEvalDef_11 (f e) (g e) s)) atTop (𝓝 (aux_sym_3839 C ω • x (zmodNnrealFinsetDef_21 C ω s))) := by
  obtain ⟨aux_sym_10411, val⟩ := tendsto_eventually_lt_of_zmod_lem C ω f g aux_sym_9131
  have cut : ∀ e, ((((p : ℝ≥0) ^ e)⁻¹ *
      ((aux_sym_2569 (wt p ω e) C (f e) (g e)).toNat : ℝ≥0) : ℝ≥0) : ℝ) =
      max ((aux_sym_2569 (wt p ω e) C (f e) (g e) : ℝ) / p ^ e) 0 := by
    intro e
    have hp : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e
    rcases le_total (aux_sym_2569 (wt p ω e) C (f e) (g e)) 0 with h | h
    · rw [Int.toNat_of_nonpos h, max_eq_right
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hp.le)]
      simp
    · have hn : (((aux_sym_2569 (wt p ω e) C (f e) (g e)).toNat : ℕ) : ℝ) =
        (aux_sym_2569 (wt p ω e) C (f e) (g e) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h
      rw [max_eq_left (div_nonneg (by exact_mod_cast h) hp.le)]
      push_cast
      rw [hn, div_eq_inv_mul]
  have aux_sym_9348 : Tendsto (fun e =>
      ((p : ℝ≥0) ^ e)⁻¹ * ((aux_sym_2569 (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (aux_sym_3839 C ω)) := by
    have := aux_sym_10411.max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [max_eq_left (aux_sym_3839 C ω).coe_nonneg] at this
    exact NNReal.tendsto_coe.1 (this.congr fun e => (cut e).symm)
  rcases (zero_le : (0 : ℝ≥0) ≤ aux_sym_3839 C ω).eq_or_lt with h0 | h0
  ·
    rw [← h0, aux_sym_10020.nnreal_eq_zero_lem_2, tendsto_iff_dist_tendsto_zero]
    rw [← h0] at aux_sym_9348
    have := (NNReal.tendsto_coe.2 aux_sym_9348).mul_const r
    rw [NNReal.coe_zero, zero_mul] at this
    refine this.congr fun e => ?_
    show _ = aux_sym_2804 _
    rw [aux_sym_10020.aux_eq_lem_14871, hx]
  ·
    refine ((aux_sym_10020.continuous_lem_7.tendsto _).comp
        (aux_sym_9348.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [val h0] with e he
    simp only [Function.comp_apply, he]

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : AuxNs2888 M} {m : ℕ} (hS : S.toAuxStruct56.AuxNs1071 m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → aux_sym_6424 M}
      (hy : ∀ v ∈ C, ∀ a, S.AuxNs99 ((y (aux_sym_138 p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (aux_sym_138 p v) = ω v)
      (s : OnePoint (ZMod p))
include hS hy hw

theorem dist_nnreal_le_of_zmod_lem_9 (e : ℕ) {f g : (ZMod p)[X]} (aux_sym_9131 : auxDef_13083 (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => w v • S.aux_sym_1808 v ⊞₂ y v) (aux_sym_138 p s))
      (((aux_sym_2569 (wt p ω e) C f g).toNat : ℝ≥0) • S.aux_sym_1808 (aux_sym_138 p (polyCoeffEvalDef_11 f g s)) ⊞₂
        (p : ℝ≥0) ^ e • aux_sym_10283 p (C.map (aux_sym_138 p)) y (aux_sym_138 p s)) ≤
      C.card * (2 * aux_sym_2804 S.toAuxStruct56.aux_decl_88 + 2 * (1 + √M.aux_sym_127)) := by
  have hq : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have aux_sym_10448 : ∀ x : OnePoint K → aux_sym_6424 M, (p : ℝ≥0) ^ e • aux_sym_10283 p (C.map (aux_sym_138 p)) x (aux_sym_138 p s) =
      aux_sym_10283 p (C.map (aux_sym_138 p)) (fun u => (p : ℝ≥0) ^ e • x u) (aux_sym_138 p s) := fun x => by
    rw [← nnreal_of_zmod_finset_lem p x (aux_sym_138 p s) C e, (eq_of_zmod_lem_126 (K := K) p e s).1]
  have aux_sym_3679 : ∀ v ∈ C, ∀ᶠ R : ℕ in atTop, dist ((p : ℝ≥0) ^ e • y (aux_sym_138 p v))
      (aux_decl_664 R ((p : ℝ≥0) ^ e • y (aux_sym_138 p v))) ≤ 1 + √M.aux_sym_127 := fun v _ =>
          eventually_filter_le_lem_66 _
  obtain ⟨R, hR⟩ := ((Filter.eventually_all_finset C).2 aux_sym_3679).exists
  obtain ⟨z', hz'⟩ : ∃ z' : OnePoint K → aux_sym_6424 M, ∀ v, z' (aux_sym_138 p v) =
      ((2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℕ) : ℝ≥0) • S.aux_sym_1808 (aux_sym_138 p v) ⊞₂ aux_decl_664 R
          ((p : ℝ≥0) ^ e • y (aux_sym_138 p v)) :=
    ⟨Function.extend (aux_sym_138 p) _ 0, fun v => (aux_sym_138 p).injective.extend_apply _ _ v⟩
  have aux_sym_5807 := eq_of_nnreal_lem_266 p hS C (n := fun v => ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊) aux_sym_9131
    (z := fun u => aux_decl_664 R ((p : ℝ≥0) ^ e • y u)) (z' := z')
        (fun v _ => ⟨R, aux_sym_10033.aux_lem_6400 R _⟩)
    (fun v aux_sym_6589 a => of_nnreal_lem_406 (hy v aux_sym_6589) hq R a) (fun v _ => hz' v) s
  have aux_sym_3399 : dist (aux_sym_10283 p (C.map (aux_sym_138 p))
      (fun u => (p : ℝ≥0) ^ e • (w u • S.aux_sym_1808 u ⊞₂ y u)) (aux_sym_138 p s))
      (aux_sym_10283 p (C.map (aux_sym_138 p)) z' (aux_sym_138 p s)) ≤ C.card * (2 * aux_sym_2804 S.toAuxStruct56.aux_decl_88 + (1 + √M.aux_sym_127)) := by
    refine (dist_sum_le_lem_6 p _ _ _ _).trans ?_
    rw [Finset.sum_map]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v aux_sym_6589 => ?_).trans_eq (nsmul_eq_mul _ _)
    show dist ((p : ℝ≥0) ^ e • (w (aux_sym_138 p v) • S.aux_sym_1808 (aux_sym_138 p v) ⊞₂ y (aux_sym_138 p v))) (z' (aux_sym_138 p v)) ≤ _
    rw [hz', aux_sym_10020.aux_sym_7451, ← mul_smul, hw v aux_sym_6589]
    refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans (add_le_add ?_ (hR v aux_sym_6589))
    have aux_sym_1303 : |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ)
        - (((2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℕ) : ℝ≥0) : ℝ)| ≤ 2 :=
      nnreal_le_of_zmod_lem p ω e v
    rw [aux_sym_10020.dist_nnreal_fld, ← aux_eq_lem_14956 S (aux_sym_138 p v)]
    exact mul_le_mul_of_nonneg_right aux_sym_1303 dist_nonneg
  have round : dist (aux_sym_10283 p (C.map (aux_sym_138 p)) (fun u => aux_decl_664 R ((p : ℝ≥0) ^ e • y u)) (aux_sym_138 p s))
      (aux_sym_10283 p (C.map (aux_sym_138 p)) (fun u => (p : ℝ≥0) ^ e • y u) (aux_sym_138 p s)) ≤
          C.card * (1 + √M.aux_sym_127) := by
    refine (dist_sum_le_lem_6 p _ _ _ _).trans ?_
    rw [Finset.sum_map]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v aux_sym_6589 => ?_).trans_eq (nsmul_eq_mul _ _)
    rw [dist_comm]
    exact hR v aux_sym_6589
  have mid : dist (aux_sym_10283 p (C.map (aux_sym_138 p)) z' (aux_sym_138 p s))
      (((aux_sym_2569 (wt p ω e) C f g).toNat : ℝ≥0) • S.aux_sym_1808 (aux_sym_138 p (polyCoeffEvalDef_11 f g s)) ⊞₂
        aux_sym_10283 p (C.map (aux_sym_138 p)) (fun u => (p : ℝ≥0) ^ e • y u) (aux_sym_138 p s)) ≤
            C.card * (1 + √M.aux_sym_127) := by
    rw [aux_sym_5807]
    exact (dist_lem_17 _ _ _).trans round
  rw [aux_sym_10448, aux_sym_10448]
  exact (dist_triangle _ _ _).trans ((add_le_add aux_sym_3399 mid).trans_eq (by ring))

theorem aux_lem_13570 : aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => w v • S.aux_sym_1808 v ⊞₂ y v) (aux_sym_138 p s) =
    aux_sym_3839 C ω • S.aux_sym_1808 (aux_sym_138 p (zmodNnrealFinsetDef_21 C ω s)) ⊞₂ aux_sym_10283 p (C.map (aux_sym_138 p)) y (aux_sym_138 p s) := by
  choose f g aux_sym_9131 _ using fun e => aux_lem_23328 (wt p ω e) (fun v => even_two_mul _) C
  have hq : ∀ e : ℕ, ((p : ℝ≥0) ^ e) ≠ 0 := fun e =>
      pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have star := tendsto_nhds_of_zmod_lem p (fun l => S.aux_sym_1808 (aux_sym_138 p l)) (fun l => aux_eq_lem_14956 S (aux_sym_138 p l)) C ω aux_sym_9131 s
  have lim := (aux_sym_10020.continuous_lem_69.tendsto _).comp
    (star.prodMk_nhds (tendsto_const_nhds (x := aux_sym_10283 p (C.map (aux_sym_138 p)) y (aux_sym_138 p s))))
  have small : Tendsto (fun e : ℕ => ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) *
      (C.card * (2 * aux_sym_2804 S.toAuxStruct56.aux_decl_88 + 2 * (1 + √M.aux_sym_127)))) atTop (𝓝 0) := by
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp)).mul_const
      ((C.card : ℝ) * (2 * aux_sym_2804 S.toAuxStruct56.aux_decl_88 + 2 * (1 + √M.aux_sym_127)))
    rw [zero_mul] at this
    exact this.congr fun e => by simp
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small)) lim
  dsimp only [Function.comp_apply]
  rw [dist_comm, ← one_smul ℝ≥0 (aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => w v • S.aux_sym_1808 v ⊞₂ y v) (aux_sym_138 p s)),
    ← one_smul ℝ≥0 (aux_sym_10283 p (C.map (aux_sym_138 p)) y (aux_sym_138 p s)), ← inv_mul_cancel₀ (hq e), mul_smul,
        mul_smul, mul_smul,
    ← aux_sym_10020.aux_sym_7451, aux_sym_10020.dist_eq_of_nnreal_lem]
  exact mul_le_mul_of_nonneg_left (dist_nnreal_le_of_zmod_lem_9 p hS C hy hw s e (aux_sym_9131 e)) (NNReal.coe_nonneg _)

end aux_sym_4249.aux_sym_1256.AuxNs560
