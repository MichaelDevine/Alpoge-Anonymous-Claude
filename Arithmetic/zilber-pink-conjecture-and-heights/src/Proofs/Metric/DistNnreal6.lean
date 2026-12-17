module

public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 AuxNs355

variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

def aux_sym_3781 (u x : aux_sym_6440 𝔏) : ℝ := v.b u (v.aux_sym_344 x) - aux_sym_6129 u x

theorem aux_eq_lem_12444 {x : aux_sym_6440 𝔏} (hx : x.aux_sym_181 = 0) : x.aux_sym_2728 = x := by
  unfold aux_sym_6440.aux_sym_2728
  rw [hx, neg_zero, aux_sym_6440.aux_eq_lem_6083]

theorem aux_le_lem_10636 {u x : aux_sym_6440 𝔏} (hu : u.aux_sym_181 = 0) (hx : x.aux_sym_181 = 0) : 0 ≤ aux_sym_3781 v u x := by
  have h := (v.dist_eq_zero_lem_4 u x).1
  rw [aux_eq_lem_12444 hu, aux_eq_lem_12444 hx] at h
  unfold aux_sym_3781
  linarith

theorem dist_le_lem_61 {y y' : aux_sym_6440 𝔏} (hy : y.aux_sym_181 = 0) (hy' : y'.aux_sym_181 = 0) {n : v.T.toAuxStruct262.X}
    (hn : v.aux_sym_10069 n = 0) : |v.b y n - v.b y' n| ≤ dist y y' * dist n AuxNs423.o := by
  have h := (v.dist_nnreal_eq_zero_lem y y').2.2.2.2 n AuxNs423.o hn v.aux_eq_zero_lem_1065
  rw [v.aux_eq_zero_lem_492, v.aux_eq_zero_lem_492, sub_zero, sub_zero, aux_eq_lem_12444 hy, aux_eq_lem_12444 hy'] at h
  exact h

theorem dist_le_lem_36 {y : aux_sym_6440 𝔏} (hy : y.aux_sym_181 = 0) {n n' : v.T.toAuxStruct262.X} (hn : v.aux_sym_10069 n = 0)
    (hn' : v.aux_sym_10069 n' = 0) : |v.b y n - v.b y n'| ≤ aux_sym_2804 y * dist n n' := by
  have h0 : ∀ m, v.b ((0 : ℝ≥0) • y) m = 0 := fun m => by
    have := v.aux_sym_1544 (0 : ℝ≥0) 0 y m
    rw [aux_sym_6440.aux_eq_lem_6083] at this
    rw [this, NNReal.coe_zero, zero_mul]
  have hz : ((0 : ℝ≥0) • y).aux_sym_181 = 0 := by rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_6440.aux_sym_8397]
  have h := (v.dist_nnreal_eq_zero_lem y ((0 : ℝ≥0) • y)).2.2.2.2 n n' hn hn'
  rw [h0, h0, sub_zero, sub_zero, aux_eq_lem_12444 hy, aux_eq_lem_12444 hz, aux_sym_10020.nnreal_eq_zero_lem_2] at h
  simpa [aux_sym_10020.aux_sym_2804] using h

theorem dist_le_lem_189 {y y' x x' : aux_sym_6440 𝔏} (hy : y.aux_sym_181 = 0) (hy' : y'.aux_sym_181 = 0) (hx : x.aux_sym_181 = 0)
    (hx' : x'.aux_sym_181 = 0) :
    |v.b y (v.aux_sym_344 x) - v.b y' (v.aux_sym_344 x')| ≤ aux_sym_2804 y * dist x x' + dist y y' * aux_sym_2804 x' := by
  have hl := v.dist_nnreal_eq_zero_lem x x'
  have h1 := dist_le_lem_36 v hy (hl.2.1) ((v.dist_nnreal_eq_zero_lem x' x).2.1) (n := v.aux_sym_344 x) (n' := v.aux_sym_344 x')
  have h2 := dist_le_lem_61 v hy hy' ((v.dist_nnreal_eq_zero_lem x' x).2.1) (n := v.aux_sym_344 x')
  rw [v.dist_eq_lem_21, aux_eq_lem_12444 hx'] at h2
  have hd : dist (v.aux_sym_344 x) (v.aux_sym_344 x') ≤ dist x x' := by
    have := hl.1
    rwa [aux_eq_lem_12444 hx, aux_eq_lem_12444 hx'] at this
  have hy0 := aux_sym_10020.aux_sym_6881 y
  calc |v.b y (v.aux_sym_344 x) - v.b y' (v.aux_sym_344 x')|
      ≤ |v.b y (v.aux_sym_344 x) - v.b y (v.aux_sym_344 x')| + |v.b y (v.aux_sym_344 x') - v.b y' (v.aux_sym_344 x')| := abs_sub_le _ _ _
    _ ≤ aux_sym_2804 y * dist (v.aux_sym_344 x) (v.aux_sym_344 x') + dist y y' * aux_sym_2804 x' := add_le_add h1 h2
    _ ≤ aux_sym_2804 y * dist x x' + dist y y' * aux_sym_2804 x' := by gcongr

theorem aux_eq_lem_13013 {x : aux_sym_6440 𝔏} (hx : x.aux_sym_181 = 0) : v.b x (v.aux_sym_344 x) = aux_sym_2804 x ^ 2 := by
  have h1 := (v.dist_eq_zero_lem_4 x x).1
  have h2 := v.dist_le_lem_175 x (v.aux_sym_344 x)
  rw [v.dist_eq_lem_21, aux_eq_lem_12444 hx] at h2
  rw [aux_eq_lem_12444 hx, aux_sym_10020.aux_sym_2604] at h1
  have h3 := (abs_le.mp h2).2
  nlinarith

theorem aux_decl_445 {x x' : aux_sym_6440 𝔏} (hx : x.aux_sym_181 = 0) (hx' : x'.aux_sym_181 = 0) :
    dist x x' ^ 2 - 2 * (aux_sym_3781 v x' x + aux_sym_3781 v x x') ≤ dist (v.aux_sym_344 x) (v.aux_sym_344 x') ^ 2 := by
  have hl := (v.dist_nnreal_eq_zero_lem x x').2.2.2.2 (v.aux_sym_344 x) (v.aux_sym_344 x') (v.dist_nnreal_eq_zero_lem x x).2.1
    (v.dist_nnreal_eq_zero_lem x' x').2.1
  rw [aux_eq_lem_12444 hx, aux_eq_lem_12444 hx', aux_eq_lem_13013 v hx, aux_eq_lem_13013 v hx'] at hl
  have hD := aux_sym_10020.dist_lem x x'
  have hc := aux_sym_10020.aux_sym_876 x x'
  have e1 := aux_le_lem_10636 v hx' hx
  have e2 := aux_le_lem_10636 v hx hx'
  unfold aux_sym_3781 at e1 e2 ⊢
  have h := (abs_le.mp hl).2
  have aux_sym_1930 := dist_nonneg (x := v.aux_sym_344 x) (y := v.aux_sym_344 x')
  have aux_sym_6653 := dist_nonneg (x := x) (y := x')
  nlinarith [sq_nonneg (dist x x' - dist (v.aux_sym_344 x) (v.aux_sym_344 x'))]

end aux_sym_9833
