module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Metric.DistNnreal4
import Proofs.Ideal.IdealRingHomDistEq
import Proofs.Topology.FilterContinuousDistMem2
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Topology.EventuallyContinuousDistLe
import Proofs.Ideal.IdealRingHomDistLe

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs2966
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}

theorem dist_le_lem_94 (Z : aux_sym_5890 B ι R) (y z : M.F) :
    dist (Z.auxDef_6224 (y ⊞₂ z)) (Z.auxDef_6224 y ⊞₂ Z.auxDef_6224 z) ^ 2 ≤
      2 * (aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z).aux_sym_2728 - aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728) := by
  have hM : aux_sym_4249.aux_sym_127 (M.Sub Unit) = 1 := aux_sym_3844.aux_sym_10508.trans B.aux_sym_1852
  have hR : aux_sym_4249.aux_sym_127 (R.Sub Unit) = 1 := aux_sym_3844.aux_sym_10508.trans Z.fld_2877
  obtain ⟨m1, n1⟩ := Z.aux_eq_lem_3563 y
  obtain ⟨aux_sym_1112, aux_sym_6544⟩ := Z.aux_eq_lem_3563 z
  obtain ⟨-, aux_sym_1186⟩ := Z.aux_eq_lem_3563 (y ⊞₂ z)
  rw [aux_sym_6440.aux_eq_lem_6867 hR, aux_sym_6440.aux_eq_lem_6867 hM, m1, aux_sym_1112]
  have aux_sym_7635 := Z.aux_le_lem_2150 (y ⊞₂ z) y
  have aux_sym_4725 := Z.aux_le_lem_2150 (y ⊞₂ z) z
  have aux_sym_5959 := aux_lem_27896 (Z.auxDef_6224 (y ⊞₂ z)) (Z.auxDef_6224 y) (Z.auxDef_6224 z)
  have e1 := AuxNs3948.aux_eq_lem_5545 y z
  have e2 := AuxNs3948.aux_eq_lem_5545 z y
  rw [aux_sym_7494 z y] at e2
  have aux_sym_8407 := aux_eq_lem_15214 y z
  have aux_sym_6691 := aux_eq_lem_15214 (Z.auxDef_6224 y) (Z.auxDef_6224 z)
  rw [n1, aux_sym_6544] at aux_sym_6691
  have d := dist_lem (Z.auxDef_6224 (y ⊞₂ z)) (Z.auxDef_6224 y ⊞₂ Z.auxDef_6224 z)
  rw [aux_sym_1186] at d
  have c1 := aux_sym_876 (y ⊞₂ z) y
  have c2 := aux_sym_876 (y ⊞₂ z) z
  have aux_sym_10146 := aux_sym_876 z y
  nlinarith

theorem aux_le_lem_6418 (Z : aux_sym_5890 B ι R) {w y z : M.F} (hw : w.aux_sym_181 = 0) (hy : y.aux_sym_181 = 0) (hz : z.aux_sym_181 = 0) :
    B.aux_sym_195.b w (B.aux_sym_195.aux_sym_344 y) + aux_sym_6129 w z -
        aux_sym_2804 w * √(2 * (aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z).aux_sym_2728 - aux_sym_6129 y z + 2 * aux_sym_2804 z)) ≤
      B.aux_sym_195.b w (B.aux_sym_195.aux_sym_344 (y ⊞₂ z)) := by
  have hb := aux_sym_9833.aux_le_lem_6957 B.aux_sym_195 hw hy hz
  have hu := AuxNs281.le_of_nnreal_lem_67 Z z y 1
  rw [_root_.one_smul, NNReal.coe_one, one_mul, aux_sym_9833.aux_eq_lem_12444 hz] at hu
  have c1 := aux_sym_876 (Z.auxDef_6224 z).aux_sym_2728 (Z.auxDef_6224 y).aux_sym_2728
  have c2 := aux_sym_876 z y
  have hd : 2 * aux_sym_9833.aux_sym_3781 B.aux_sym_195 z y ≤ 2 * (aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z).aux_sym_2728 - aux_sym_6129 y z + 2 * aux_sym_2804 z) := by
    unfold aux_sym_9833.aux_sym_3781
    linarith
  have hs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (aux_sym_6881 w)
  linarith

theorem aux_lem_31677 (Z : aux_sym_5890 B ι R) {y y' : M.F} (hy : y.aux_sym_181 = 0) (hy' : y'.aux_sym_181 = 0) {t₀ : ℝ≥0}
    (ht : 0 < t₀) {w : ℝ} (hw : dist (B.aux_sym_195.aux_sym_344 (t₀ • y)) (B.aux_sym_195.aux_sym_344 (t₀ • y')) ≤ w) :
    dist (Z.auxDef_6224 y) (Z.auxDef_6224 y') ^ 2 ≤ aux_sym_2804 y' ^ 2 - aux_sym_2804 y ^ 2 + 2 * aux_sym_2804 y * (w + 2) / t₀ := by
  have aux_sym_9449 : (0 : ℝ) < t₀ := ht
  have h_step_40749 : (t₀ • y).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hy, mul_zero]
  have h_step_11048 : (t₀ • y').aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hy', mul_zero]
  have h1 := (B.aux_sym_195.dist_eq_zero_lem_4 y (t₀ • y)).1
  rw [aux_sym_9833.aux_eq_lem_12444 hy, aux_sym_9833.aux_eq_lem_12444 h_step_40749, eq_of_nnreal_lem_359, aux_sym_2604] at h1
  have h2 := aux_sym_9833.dist_le_lem_36 B.aux_sym_195 hy (B.aux_sym_195.dist_nnreal_eq_zero_lem (t₀ • y) (t₀ • y)).2.1
    (B.aux_sym_195.dist_nnreal_eq_zero_lem (t₀ • y') (t₀ • y')).2.1
  have h2' := (abs_le.mp h2).2
  have h3 := AuxNs281.le_of_nnreal_lem_67 Z y y' t₀
  obtain ⟨m1, n1⟩ := Z.aux_eq_lem_3563 y
  obtain ⟨aux_sym_1112, aux_sym_6544⟩ := Z.aux_eq_lem_3563 y'
  rw [aux_sym_9833.aux_eq_lem_12444 hy, aux_sym_9833.aux_eq_lem_12444 (m1.trans hy), aux_sym_9833.aux_eq_lem_12444 (aux_sym_1112.trans hy')] at h3
  have d := dist_lem (Z.auxDef_6224 y) (Z.auxDef_6224 y')
  rw [n1, aux_sym_6544] at d
  have hw' := mul_le_mul_of_nonneg_left hw (aux_sym_6881 y)
  have key : (t₀ : ℝ) * aux_sym_2804 y ^ 2 ≤ t₀ * aux_sym_6129 (Z.auxDef_6224 y) (Z.auxDef_6224 y') + aux_sym_2804 y * w + 2 * aux_sym_2804 y := by linarith
  set X := 2 * aux_sym_2804 y * (w + 2) / t₀ with hX
  have e : X * t₀ = 2 * aux_sym_2804 y * (w + 2) := by rw [hX]; field_simp
  have aux_sym_5555 : 0 ≤ aux_sym_6129 (Z.auxDef_6224 y) (Z.auxDef_6224 y') - aux_sym_2804 y ^ 2 + X / 2 := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc aux_sym_9449
    nlinarith
  linarith

theorem aux_decl_645 {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) {y z : aux_sym_6440 𝔏} (hy : y.aux_sym_181 = 0) (hz : z.aux_sym_181 = 0)
    (n : v.T.toAuxStruct262.X) (hn : v.aux_sym_10069 n = 0) {t : ℝ≥0} (ht : 0 < t) :
    v.b y n + v.b z n - dist n AuxNs423.o ^ 2 / (2 * t) -
        (aux_sym_9833.aux_sym_3781 v ((2 * t) • y) ((2 * t) • z) + aux_sym_9833.aux_sym_3781 v ((2 * t) • z) ((2 * t) • y)) / (4 * t) -
        aux_sym_2804 (y ⊞₂ z) *
          √((aux_sym_9833.aux_sym_3781 v ((2 * t) • y) ((2 * t) • z) + aux_sym_9833.aux_sym_3781 v ((2 * t) • z) ((2 * t) • y)) / 2) ≤
      v.b (y ⊞₂ z) n := by
  set s := y ⊞₂ z with h_step_18713
  set Y := (2 * t) • y with hY
  set aux_sym_10992 := (2 * t) • z with aux_sym_5944
  set Δ := aux_sym_9833.aux_sym_3781 v Y aux_sym_10992 + aux_sym_9833.aux_sym_3781 v aux_sym_10992 Y with hΔ
  have aux_sym_9449 : (0 : ℝ) < t := ht
  have h_step_31370 : Y.aux_sym_181 = 0 := by rw [hY, aux_sym_6440.aux_sym_1080, hy, mul_zero]
  have h_step_24546 : aux_sym_10992.aux_sym_181 = 0 := by rw [aux_sym_5944, aux_sym_6440.aux_sym_1080, hz, mul_zero]
  have aux_sym_4595 : s.aux_sym_181 = 0 := by rw [h_step_18713, aux_sym_6440.aux_eq_lem_2289, hy, hz, add_zero]
  have h_step_40784 : (t • s).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, aux_sym_4595, mul_zero]
  have h_step_6520 : ((1 : ℝ) / 2) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG : aux_sym_3431 Y aux_sym_10992 (1 / 2) = t • s := by
    rw [aux_eq_lem_15348 _ _ h_step_6520]
    have h1 : (1 - 1 / 2 : ℝ).toNNReal = 1 / 2 := by ext; norm_num [Real.coe_toNNReal']
    have h2 : (1 / 2 : ℝ).toNNReal = 1 / 2 := by ext; norm_num [Real.coe_toNNReal']
    have h3 : (1 / 2 : ℝ≥0) * (2 * t) = t := by rw [← mul_assoc]; norm_num
    rw [h1, h2, hY, aux_sym_5944, smul_smul, smul_smul, h3, h_step_18713, aux_sym_7451]
  have aux_sym_2192 := (v.dist_eq_zero_lem_4 Y Y).2 n hn
  have h_step_10233 := (v.dist_eq_zero_lem_4 aux_sym_10992 aux_sym_10992).2 n hn
  rw [aux_sym_9833.aux_eq_lem_12444 h_step_31370] at aux_sym_2192
  rw [aux_sym_9833.aux_eq_lem_12444 h_step_24546] at h_step_10233
  have aux_sym_4699 : v.b Y n = 2 * t * v.b y n := by
    have h := v.aux_sym_1544 (2 * t) 0 y n
    rw [aux_sym_6440.aux_eq_lem_6083] at h
    rw [hY, h]
    push_cast
    ring
  have h_step_29746 : v.b aux_sym_10992 n = 2 * t * v.b z n := by
    have h := v.aux_sym_1544 (2 * t) 0 z n
    rw [aux_sym_6440.aux_eq_lem_6083] at h
    rw [aux_sym_5944, h]
    push_cast
    ring
  have aux_sym_4386 : aux_sym_2804 Y = 2 * t * aux_sym_2804 y := by rw [hY, aux_eq_lem_14871]; push_cast; ring
  have h_step_54634 : aux_sym_2804 aux_sym_10992 = 2 * t * aux_sym_2804 z := by rw [aux_sym_5944, aux_eq_lem_14871]; push_cast; ring
  rw [aux_sym_4699, aux_sym_4386] at aux_sym_2192
  rw [h_step_29746, h_step_54634] at h_step_10233
  have h_step_17096 : dist Y aux_sym_10992 = 2 * t * dist y z := by rw [hY, aux_sym_5944, aux_sym_10020.dist_eq_of_nnreal_lem]; push_cast; ring
  have h_step_1592 := aux_sym_9833.aux_decl_445 v h_step_31370 h_step_24546
  rw [h_step_17096] at h_step_1592
  have aux_sym_7077 := dist_le_lem_306 (v.aux_sym_344 Y) (v.aux_sym_344 aux_sym_10992) n h_step_6520
  have h_step_5591 : dist (v.aux_sym_344 (t • s)) (v.aux_sym_344 Y) ≤ dist (t • s) Y := by
    have h := (v.dist_nnreal_eq_zero_lem (t • s) Y).1
    rwa [aux_sym_9833.aux_eq_lem_12444 h_step_40784, aux_sym_9833.aux_eq_lem_12444 h_step_31370] at h
  have h_step_25692 : dist (v.aux_sym_344 (t • s)) (v.aux_sym_344 aux_sym_10992) ≤ dist (t • s) aux_sym_10992 := by
    have h := (v.dist_nnreal_eq_zero_lem (t • s) aux_sym_10992).1
    rwa [aux_sym_9833.aux_eq_lem_12444 h_step_40784, aux_sym_9833.aux_eq_lem_12444 h_step_24546] at h
  have c1 : dist Y (t • s) ^ 2 ≤ (1 / 2) ^ 2 * dist Y aux_sym_10992 ^ 2 := by
    have h := dist_le_lem_306 Y aux_sym_10992 Y h_step_6520
    rw [dist_self, hG] at h
    nlinarith [h]
  have c2 : dist aux_sym_10992 (t • s) ^ 2 ≤ (1 / 2) ^ 2 * dist Y aux_sym_10992 ^ 2 := by
    have h := dist_le_lem_306 Y aux_sym_10992 aux_sym_10992 h_step_6520
    rw [dist_self, hG, dist_comm aux_sym_10992 Y] at h
    nlinarith [h]
  have aux_sym_10582 : dist (v.aux_sym_344 (t • s)) (v.aux_sym_344 Y) ^ 2 ≤ (1 / 2) ^ 2 * dist Y aux_sym_10992 ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg h_step_5591 2
    rw [dist_comm (t • s) Y] at h
    linarith
  have aux_sym_1410 : dist (v.aux_sym_344 (t • s)) (v.aux_sym_344 aux_sym_10992) ^ 2 ≤ (1 / 2) ^ 2 * dist Y aux_sym_10992 ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg h_step_25692 2
    rw [dist_comm (t • s) aux_sym_10992] at h
    linarith
  rw [h_step_17096] at aux_sym_10582 aux_sym_1410
  have h_step_52317 := dist_le_lem_306 (v.aux_sym_344 Y) (v.aux_sym_344 aux_sym_10992) (v.aux_sym_344 (t • s)) h_step_6520
  have aux_sym_1682 : 0 ≤ Δ := add_nonneg (aux_sym_9833.aux_le_lem_10636 v h_step_31370 h_step_24546) (aux_sym_9833.aux_le_lem_10636 v h_step_24546 h_step_31370)
  have hA : dist (v.aux_sym_344 (t • s)) (aux_sym_3431 (v.aux_sym_344 Y) (v.aux_sym_344 aux_sym_10992) (1 / 2)) ^ 2 ≤ Δ / 2 := by
    rw [hΔ]
    linarith [h_step_52317, h_step_1592, aux_sym_10582, aux_sym_1410]
  have hd : dist (v.aux_sym_344 (t • s)) (aux_sym_3431 (v.aux_sym_344 Y) (v.aux_sym_344 aux_sym_10992) (1 / 2)) ≤ √(Δ / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hA)
  have hbs := (v.dist_eq_zero_lem_4 s (t • s)).1
  rw [aux_sym_9833.aux_eq_lem_12444 aux_sym_4595, aux_sym_9833.aux_eq_lem_12444 h_step_40784, eq_of_nnreal_lem_359, aux_sym_2604] at hbs
  have h_step_6200 := (v.dist_nnreal_eq_zero_lem (t • s) (t • s)).2.1
  have hlip := (abs_le.mp (aux_sym_9833.dist_le_lem_36 v aux_sym_4595 hn h_step_6200)).1
  have h_step_35581 := dist_triangle n (aux_sym_3431 (v.aux_sym_344 Y) (v.aux_sym_344 aux_sym_10992) (1 / 2)) (v.aux_sym_344 (t • s))
  have hdc := dist_comm (aux_sym_3431 (v.aux_sym_344 Y) (v.aux_sym_344 aux_sym_10992) (1 / 2)) (v.aux_sym_344 (t • s))
  have hs0 := aux_sym_6881 s
  have h_step_22317 : dist n (v.aux_sym_344 (t • s)) ≤ dist n (aux_sym_3431 (v.aux_sym_344 Y) (v.aux_sym_344 aux_sym_10992) (1 / 2)) + √(Δ / 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h_step_22317 hs0
  have aux_sym_6886 : aux_sym_2804 s ^ 2 = 2 * aux_sym_2804 y ^ 2 + 2 * aux_sym_2804 z ^ 2 - dist y z ^ 2 := by
    have h1 := aux_eq_lem_15214 y z
    have h2 := dist_lem y z
    rw [h_step_18713]
    linarith
  set A := dist n (aux_sym_3431 (v.aux_sym_344 Y) (v.aux_sym_344 aux_sym_10992) (1 / 2)) with h_step_53407
  have A2 : A ^ 2 ≤ dist n AuxNs423.o ^ 2 + t ^ 2 * aux_sym_2804 s ^ 2 - 2 * t * (v.b y n + v.b z n) + Δ / 2 := by
    have aux_sym_5314 : (t : ℝ) ^ 2 * aux_sym_2804 s ^ 2 = 2 * t ^ 2 * aux_sym_2804 y ^ 2 + 2 * t ^ 2 * aux_sym_2804 z ^ 2 - t ^ 2 * dist y z ^ 2 := by
      rw [aux_sym_6886]; ring
    rw [hΔ]
    linarith [aux_sym_7077, aux_sym_2192, h_step_10233, h_step_1592, aux_sym_5314]
  have am : 2 * t * (aux_sym_2804 s * A) ≤ t ^ 2 * aux_sym_2804 s ^ 2 + A ^ 2 := by
    linarith [sq_nonneg (t * aux_sym_2804 s - A)]
  set aux_sym_8729 := dist n AuxNs423.o ^ 2 / (2 * (t : ℝ)) with hX1
  set aux_sym_5471 := Δ / (4 * (t : ℝ)) with hX2
  have e1 : aux_sym_8729 * (2 * t) = dist n AuxNs423.o ^ 2 := by rw [hX1]; field_simp
  have e2 : aux_sym_5471 * (4 * t) = Δ := by rw [hX2]; field_simp
  have hsA : aux_sym_2804 s * A ≤ t * aux_sym_2804 s ^ 2 + aux_sym_8729 - (v.b y n + v.b z n) + aux_sym_5471 := by
    by_contra hc
    push_neg at hc
    have h := mul_lt_mul_of_pos_left hc aux_sym_9449
    linarith
  linarith

theorem le_of_nnreal_lem_114 {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) {u z : aux_sym_6440 𝔏} (hu : u.aux_sym_181 = 0) (hz : z.aux_sym_181 = 0)
    {r : ℝ≥0} (hr : 0 < r) {e : ℝ} (he : aux_sym_9833.aux_sym_3781 v u (r • z) ≤ e) :
    aux_sym_9833.aux_sym_3781 v z u ≤ e * (1 / r + aux_sym_2804 z / aux_sym_2804 u) + r * aux_sym_2804 z ^ 2 / 2 := by
  have h_step_28515 : (r • z).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hz, mul_zero]
  have hr0 : (0 : ℝ) < r := hr
  have e0 : 0 ≤ e := (aux_sym_9833.aux_le_lem_10636 v hu h_step_28515).trans he
  have hvu := (v.dist_nnreal_eq_zero_lem u u).2.1
  have h_step_27208 := (v.dist_nnreal_eq_zero_lem (r • z) (r • z)).2.1
  have hB := (v.dist_eq_zero_lem_4 (r • z) (r • z)).2 (v.aux_sym_344 u) hvu
  rw [v.dist_eq_lem_21, aux_sym_9833.aux_eq_lem_12444 hu, aux_sym_9833.aux_eq_lem_12444 h_step_28515, aux_eq_lem_14871] at hB
  have hbs : v.b (r • z) (v.aux_sym_344 u) = r * v.b z (v.aux_sym_344 u) := by
    have h := v.aux_sym_1544 r 0 z (v.aux_sym_344 u)
    rwa [aux_sym_6440.aux_eq_lem_6083] at h
  rw [hbs] at hB
  have hL := aux_sym_9833.dist_le_lem_36 v hu h_step_27208 hvu
  have hL' := (abs_le.mp hL).1
  rw [aux_sym_9833.aux_eq_lem_13013 v hu] at hL'
  rw [dist_comm (v.aux_sym_344 (r • z)) (v.aux_sym_344 u)] at hL'
  unfold aux_sym_9833.aux_sym_3781 at he ⊢
  rw [eq_of_nnreal_lem_359] at he
  rw [aux_sym_876 z u]
  have key : 2 * r * (v.b z (v.aux_sym_344 u) - aux_sym_6129 u z) ≤ 2 * e + r ^ 2 * aux_sym_2804 z ^ 2 := by
    linarith [sq_nonneg (aux_sym_2804 u - dist (v.aux_sym_344 u) (v.aux_sym_344 (r • z)))]
  have t1 : v.b z (v.aux_sym_344 u) - aux_sym_6129 u z ≤ e / r + r * aux_sym_2804 z ^ 2 / 2 := by
    have q : e / r * r = e := by field_simp
    nlinarith
  have t2 : 0 ≤ e * (aux_sym_2804 z / aux_sym_2804 u) := mul_nonneg e0 (div_nonneg (aux_sym_6881 z) (aux_sym_6881 u))
  have aux_sym_9222 : e * (1 / r + aux_sym_2804 z / aux_sym_2804 u) = e / r + e * (aux_sym_2804 z / aux_sym_2804 u) := by ring
  linarith

theorem of_nnreal_lem_367 {K : Type} [Field K] {N : aux_sym_3844.{0} K} {ξ α k ζ : N.F} {t' : ℝ≥0} (ht' : 0 < t') {δ : ℝ}
    (hd : dist ξ α ≤ aux_sym_2804 k) (hk : aux_sym_2804 k ^ 2 - δ ≤ aux_sym_6129 ξ k) (hα : aux_sym_6129 α (ζ ⊞₂ t' • k) ≤ t' * δ) :
    aux_sym_6129 ξ ζ ≤ aux_sym_6129 k ζ + aux_sym_2804 ζ ^ 2 / (2 * t') + 2 * t' * δ := by
  have ht : (0 : ℝ) < t' := ht'
  have h1 : aux_sym_6129 ξ ζ + t' * aux_sym_6129 ξ k ≤ aux_sym_6129 ξ (ζ ⊞₂ t' • k) := by
    have h := aux_lem_27896 ξ ζ (t' • k)
    rwa [eq_of_nnreal_lem_359] at h
  have h2 : aux_sym_6129 ξ (ζ ⊞₂ t' • k) - aux_sym_6129 α (ζ ⊞₂ t' • k) ≤ aux_sym_2804 (ζ ⊞₂ t' • k) * dist ξ α := by
    have h := dist_le_lem_5 (ζ ⊞₂ t' • k) ξ α
    rwa [aux_sym_876 (ζ ⊞₂ t' • k) ξ, aux_sym_876 (ζ ⊞₂ t' • k) α] at h
  have h3 : aux_sym_2804 (ζ ⊞₂ t' • k) ^ 2 = aux_sym_2804 ζ ^ 2 + (t' : ℝ) ^ 2 * aux_sym_2804 k ^ 2 + 2 * t' * aux_sym_6129 k ζ := by
    rw [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876 ζ k]
    ring
  have h4 : aux_sym_2804 (ζ ⊞₂ t' • k) * dist ξ α ≤ aux_sym_2804 (ζ ⊞₂ t' • k) * aux_sym_2804 k :=
    mul_le_mul_of_nonneg_left hd (aux_sym_6881 _)
  have h5 : 2 * t' * (aux_sym_2804 (ζ ⊞₂ t' • k) * aux_sym_2804 k) ≤ aux_sym_2804 (ζ ⊞₂ t' • k) ^ 2 + (t' : ℝ) ^ 2 * aux_sym_2804 k ^ 2 := by
    nlinarith [sq_nonneg (aux_sym_2804 (ζ ⊞₂ t' • k) - t' * aux_sym_2804 k)]
  have aux_sym_10106 : (t' : ℝ) * (aux_sym_2804 k ^ 2 - δ) ≤ t' * aux_sym_6129 ξ k := mul_le_mul_of_nonneg_left hk ht.le
  have hA : aux_sym_6129 ξ ζ ≤ 2 * t' * δ + aux_sym_2804 (ζ ⊞₂ t' • k) * aux_sym_2804 k - t' * aux_sym_2804 k ^ 2 := by linarith
  have hB := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * t')
  have hC : 2 * t' * aux_sym_6129 ξ ζ ≤ 2 * t' * (aux_sym_6129 k ζ + 2 * t' * δ) + aux_sym_2804 ζ ^ 2 := by nlinarith
  have e : aux_sym_2804 ζ ^ 2 / (2 * (t' : ℝ)) * (2 * t') = aux_sym_2804 ζ ^ 2 := by field_simp
  nlinarith

end aux_sym_10207.AuxNs2966
