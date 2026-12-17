module
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_10020

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem dist_le_lem_146 (x y z : X) :
    dist z (AuxNs355.mid x y) ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4 := by
  have h := AuxNs355.dist_le_lem_306 x y z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e : AuxNs355.mid x y = AuxNs355.aux_sym_3431 x y (1 / 2) := rfl
  rw [e]
  linarith

theorem dist_le_lem_262 (x y : X) : dist x (AuxNs355.mid x y) ^ 2 ≤ dist x y ^ 2 / 4 := by
  have h := dist_le_lem_146 x y x
  rw [dist_self] at h
  linarith

theorem dist_le_lem_209 (x y : X) : dist y (AuxNs355.mid x y) ^ 2 ≤ dist x y ^ 2 / 4 := by
  have h := dist_le_lem_146 x y y
  rw [dist_self, dist_comm y x] at h
  linarith

theorem dist_le_lem_300 (x y a b : X) :
    dist x b ^ 2 + dist y a ^ 2 ≤ dist x a ^ 2 + dist y b ^ 2 + 2 * dist x y * dist a b := by
  have h := dist_le_lem_38 x y a b
  have e1 := dist_lem x a
  have e2 := dist_lem y a
  have aux_sym_7858 := dist_lem x b
  have aux_sym_755 := dist_lem y b
  linarith

theorem nnreal_eq_lem_44 (x y : X) : x ⊞₂ y = AuxNs355.mid ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) := by
  rw [nnreal_eq_lem_27, ← aux_sym_7451, smul_smul]
  norm_num

theorem dist_le_of_nnreal_lem_20 {A B F x y S : X} {r : ℝ≥0} (hx : x = A ⊞₂ r • F) (hy : y = B ⊞₂ r • F)
    (hS : S = A ⊞₂ B) : dist (x ⊞₂ y) (S ⊞₂ (2 * r) • F) ^ 2 ≤ dist A B ^ 2 - dist x y ^ 2 := by
  have aux_sym_8270 : aux_sym_2804 x ^ 2 = aux_sym_2804 A ^ 2 + r ^ 2 * aux_sym_2804 F ^ 2 + 2 * r * aux_sym_6129 A F := by
    rw [hx, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359]; ring
  have ny : aux_sym_2804 y ^ 2 = aux_sym_2804 B ^ 2 + r ^ 2 * aux_sym_2804 F ^ 2 + 2 * r * aux_sym_6129 B F := by
    rw [hy, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359]; ring
  have aux_sym_3125 : aux_sym_2804 S ^ 2 = aux_sym_2804 A ^ 2 + aux_sym_2804 B ^ 2 + 2 * aux_sym_6129 A B := by rw [hS, aux_eq_lem_15214]
  have nu := aux_eq_lem_15214 x y
  have aux_sym_8261 : aux_sym_2804 (S ⊞₂ (2 * r) • F) ^ 2 = aux_sym_2804 S ^ 2 + 4 * r ^ 2 * aux_sym_2804 F ^ 2 + 4 * r * aux_sym_6129 S F := by
    rw [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359]; push_cast; ring
  have duv := dist_lem (x ⊞₂ y) (S ⊞₂ (2 * r) • F)
  have h_step_41417 := dist_lem x y
  have h_step_20516 := dist_lem A B
  have p1 := aux_lem_27896 (x ⊞₂ y) S ((2 * r) • F)
  rw [eq_of_nnreal_lem_359] at p1
  push_cast at p1
  have p2 := aux_lem_27896 S x y
  have aux_sym_838 := aux_lem_27896 S A (r • F)
  rw [eq_of_nnreal_lem_359, ← hx] at aux_sym_838
  have aux_sym_2364 := aux_lem_27896 S B (r • F)
  rw [eq_of_nnreal_lem_359, ← hy] at aux_sym_2364
  have aux_sym_7726 := aux_lem_27896 A A B
  rw [← hS, aux_sym_2604] at aux_sym_7726
  have aux_sym_8279 := aux_lem_27896 B A B
  rw [← hS, aux_sym_2604] at aux_sym_8279
  have aux_sym_9678 := aux_lem_27896 F x y
  rw [aux_sym_876 F (x ⊞₂ y)] at aux_sym_9678
  have aux_sym_9482 := aux_lem_27896 F A (r • F)
  rw [eq_of_nnreal_lem_359, aux_sym_2604, ← hx, aux_sym_876 F A] at aux_sym_9482
  have h_step_15049 := aux_lem_27896 F B (r • F)
  rw [eq_of_nnreal_lem_359, aux_sym_2604, ← hy, aux_sym_876 F B] at h_step_15049
  have hr : (0 : ℝ) ≤ r := r.2
  have h_step_35026 := mul_le_mul_of_nonneg_left (le_trans (add_le_add aux_sym_9482 h_step_15049) aux_sym_9678) (by positivity : (0 : ℝ) ≤ 2 * r)
  have c1 := aux_sym_876 (x ⊞₂ y) S
  have aux_sym_10146 := aux_sym_876 A S
  have aux_sym_10046 := aux_sym_876 B S
  have aux_sym_4544 := aux_sym_876 B A
  linarith

theorem dist_nnreal_lem_2 (A B F : X) (r : ℝ≥0) :
    dist ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B) ^ 2 =
      (dist ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F)) ^ 2 + dist ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F)) ^ 2) / 2 -
        dist A B ^ 2 - 4 * r * (aux_sym_6129 (A ⊞₂ B) F - aux_sym_6129 A F - aux_sym_6129 B F) := by
  have d1 := dist_lem ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B)
  have d2 := dist_lem ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F))
  have d3 := dist_lem ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F))
  have aux_sym_5663 := dist_lem A B
  have n1 : aux_sym_2804 ((2 : ℝ≥0) • (r • F)) = 2 * r * aux_sym_2804 F := by rw [aux_eq_lem_14871, aux_eq_lem_14871]; push_cast; ring
  have aux_sym_6544 : aux_sym_2804 ((2 : ℝ≥0) • A) = 2 * aux_sym_2804 A := by rw [aux_eq_lem_14871]; push_cast; ring
  have aux_sym_1186 : aux_sym_2804 ((2 : ℝ≥0) • B) = 2 * aux_sym_2804 B := by rw [aux_eq_lem_14871]; push_cast; ring
  have aux_sym_9071 := aux_eq_lem_15214 A B
  have aux_sym_7635 : aux_sym_6129 ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B) = 2 * r * aux_sym_6129 (A ⊞₂ B) F := by
    rw [aux_sym_1725, aux_sym_1725, aux_sym_876 F]; push_cast; ring
  have aux_sym_4725 : aux_sym_6129 ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F)) = 4 * r * aux_sym_6129 A F := by
    rw [aux_sym_3973, eq_of_nnreal_lem_359]; push_cast; ring
  have aux_sym_5959 : aux_sym_6129 ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F)) = 4 * r * aux_sym_6129 B F := by
    rw [aux_sym_3973, eq_of_nnreal_lem_359]; push_cast; ring
  rw [n1, aux_sym_9071, aux_sym_7635] at d1
  rw [aux_sym_6544, n1, aux_sym_4725] at d2
  rw [aux_sym_1186, n1, aux_sym_5959] at d3
  rw [d1, d2, d3]
  linarith

theorem dist_le_lem_378 {a b f x y S : X} (hx : x = AuxNs355.mid a f) (hy : y = AuxNs355.mid b f)
    (hS : S = AuxNs355.mid a b) :
    dist f S ^ 2 ≤ (dist a f ^ 2 + dist b f ^ 2) / 2 + dist x y * dist a b - dist a b ^ 2 / 2 - dist x y ^ 2 := by
  have h1 := dist_le_lem_146 x y f
  have h2 := dist_le_lem_209 a f
  rw [← hx] at h2
  have h3 := dist_le_lem_209 b f
  rw [← hy] at h3
  have h4 := dist_le_lem_146 x y S
  rw [dist_comm S x, dist_comm S y] at h4
  have h5 := dist_le_lem_146 a b x
  rw [← hS] at h5
  have aux_sym_10106 := dist_le_lem_146 a b y
  rw [← hS] at aux_sym_10106
  have h7 := dist_le_lem_262 a f
  rw [← hx, dist_comm a x] at h7
  have h_step_21241 := dist_le_lem_262 b f
  rw [← hy, dist_comm b y] at h_step_21241
  have h_step_256 := dist_le_lem_300 x y a b
  have h_step_42554 := dist_triangle f (AuxNs355.mid x y) S
  rw [dist_comm (AuxNs355.mid x y) S] at h_step_42554
  have h_step_11541 := pow_le_pow_left₀ dist_nonneg h_step_42554 2
  have h12 := sq_nonneg (dist f (AuxNs355.mid x y) - dist S (AuxNs355.mid x y))
  nlinarith

theorem dist_le_of_nnreal_lem_3 {A B F x y : X} {r : ℝ≥0} (hx : x = A ⊞₂ r • F) (hy : y = B ⊞₂ r • F) :
    (dist A B - dist x y) ^ 2 ≤ 4 * r * (aux_sym_6129 (A ⊞₂ B) F - aux_sym_6129 A F - aux_sym_6129 B F) := by
  have key := dist_le_lem_378 (hx.trans (nnreal_eq_lem_44 A (r • F))) (hy.trans (nnreal_eq_lem_44 B (r • F)))
    (nnreal_eq_lem_44 A B)
  have h_step_31321 := dist_nnreal_lem_2 A B F r
  have h_step_32913 : dist ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • B) = 2 * dist A B := by rw [aux_sym_10020.dist_eq_of_nnreal_lem]; push_cast; ring
  rw [h_step_32913] at key
  nlinarith

theorem aux_le_lem_3327 {c D t : ℝ} (hD0 : 0 ≤ D) (h_step_3241 : D ≤ c) (h : (c - D) ^ 2 ≤ 4 * t) :
    c ^ 2 - D ^ 2 ≤ 4 * c * √t := by
  have ht : 0 ≤ t := by nlinarith [sq_nonneg (c - D)]
  have hs := Real.sq_sqrt ht
  have hs0 := Real.sqrt_nonneg t
  have h1 : c - D ≤ 2 * √t := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < c - D + 2 * √t)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c + D),
    mul_le_mul_of_nonneg_left (by linarith : c + D ≤ 2 * c) (by linarith : (0 : ℝ) ≤ 2 * √t)]

theorem dist_le_of_nnreal_lem_67 (A B F : X) (r : ℝ≥0) :
    dist ((A ⊞₂ r • F) ⊞₂ (B ⊞₂ r • F)) ((A ⊞₂ B) ⊞₂ (2 * r) • F) ^ 2 ≤
      4 * dist A B * √(r * (aux_sym_6129 (A ⊞₂ B) F - aux_sym_6129 A F - aux_sym_6129 B F)) := by
  have h1 := dist_le_of_nnreal_lem_20 (A := A) (B := B) (F := F) (r := r) rfl rfl rfl
  have h2 := dist_le_of_nnreal_lem_3 (A := A) (B := B) (F := F) (r := r) (x := A ⊞₂ r • F) (y := B ⊞₂ r • F) rfl rfl
  have hD : dist (A ⊞₂ r • F) (B ⊞₂ r • F) ≤ dist A B := by
    have h := dist_lem_19 A (r • F) B (r • F)
    rwa [dist_self, add_zero] at h
  refine h1.trans (aux_le_lem_3327 dist_nonneg hD ?_)
  linarith

end aux_sym_9833
