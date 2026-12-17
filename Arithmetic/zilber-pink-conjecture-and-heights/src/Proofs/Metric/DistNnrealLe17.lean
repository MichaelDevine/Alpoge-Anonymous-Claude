module

public import Proofs.Topology.EventuallyContinuousDistLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 AuxNs355

variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem dist_le_of_nnreal_lem_12 (y u : aux_sym_6440 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • y) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h1 := aux_sym_10020.dist_lem (t • (y ⊞₂ u)) ((2 * t) • y)
  rw [aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.aux_sym_3973, mul_pow, mul_pow, aux_sym_10020.aux_eq_lem_15214] at h1
  have h2 := aux_sym_10020.aux_lem_27896 y y u
  rw [aux_sym_10020.aux_sym_2604] at h2
  have h3 : aux_sym_6129 (y ⊞₂ u) y = aux_sym_6129 y (y ⊞₂ u) := aux_sym_10020.aux_sym_876 _ _
  have h4 := aux_sym_10020.dist_lem y u
  have ht : (0 : ℝ) ≤ t := t.2
  push_cast at h1
  rw [h1, h4, h3]
  nlinarith [mul_nonneg (mul_nonneg ht ht) (sub_nonneg.mpr h2)]

theorem dist_le_of_nnreal_lem_72 (y u : aux_sym_6440 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • u) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h := dist_le_of_nnreal_lem_12 u y t
  rwa [aux_sym_10020.aux_sym_7494 u y, dist_comm u y] at h

theorem aux_le_lem_2633 {X P Q T D : ℝ} (h : X ≤ (1 - 1 / 2) * P + 1 / 2 * Q - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (hP : P ≤ T ^ 2 * D ^ 2) (hQ : Q ≤ T ^ 2 * D ^ 2) : X ≤ 0 := by
  nlinarith

theorem aux_le_lem_7032 {M A₁ A₂ N T a b c D w b₁ b₂ : ℝ}
    (hnp : M ≤ (1 - 1 / 2) * A₁ + 1 / 2 * A₂ - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (h₁ : A₁ ≤ N + (2 * T * a) ^ 2 - 2 * (2 * T * b₁)) (h₂ : A₂ ≤ N + (2 * T * b) ^ 2 - 2 * (2 * T * b₂))
    (hD : D ^ 2 = a ^ 2 + b ^ 2 - 2 * c) (hW : w ^ 2 = a ^ 2 + b ^ 2 + 2 * c) :
    M ≤ N + T ^ 2 * w ^ 2 - 2 * T * (b₁ + b₂) := by
  nlinarith

theorem aux_le_lem_8507 {r d N t B S : ℝ} (hr : 0 < r) (h1 : (t * r ^ 2 - B) ^ 2 ≤ (r * d) ^ 2)
    (aux_sym_5369 : d ^ 2 ≤ N ^ 2 + t ^ 2 * r ^ 2 - 2 * t * S) : 2 * t * (S - B) ≤ N ^ 2 := by
  have h_step_40827 := mul_le_mul_of_nonneg_left aux_sym_5369 (sq_nonneg r)
  have h2 : r ^ 2 * (2 * t * (S - B)) ≤ r ^ 2 * N ^ 2 := by nlinarith [sq_nonneg B]
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem dist_le_of_nnreal_lem_44 {y u : aux_sym_6440 𝔏} (hy : y.aux_sym_181 = 0) (hu : u.aux_sym_181 = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.aux_sym_344 (t • y)) (v.aux_sym_344 (t • u)) = t * dist y u) {n : v.T.toAuxStruct262.X}
    (hn : v.aux_sym_10069 n = 0) (t : ℝ≥0) (ht : 0 < t)
    (hA : aux_sym_2804 (y ⊞₂ u) * dist n AuxNs423.o ≤ t * aux_sym_2804 (y ⊞₂ u) ^ 2) :
    2 * t * (v.b y n + v.b u n - v.b (y ⊞₂ u) n) ≤ dist n AuxNs423.o ^ 2 := by
  set w := y ⊞₂ u with h_step_21501
  have hw : w.aux_sym_181 = 0 := by rw [h_step_21501, aux_sym_6440.aux_eq_lem_2289, hy, hu, add_zero]
  have hm : (t • w).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hw, mul_zero]
  have ha : ((2 * t) • y).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hy, mul_zero]
  have ha' : ((2 * t) • u).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hu, mul_zero]
  have aux_sym_6778 : (0 : ℝ) < t := ht
  set aux_sym_1531 := dist y u
  set a := v.aux_sym_344 ((2 * t) • y)
  set a' := v.aux_sym_344 ((2 * t) • u)
  set m := v.aux_sym_344 (t • w)
  have aux_sym_10627 : dist m a ^ 2 ≤ (t : ℝ) ^ 2 * aux_sym_1531 ^ 2 := by
    have h := (v.dist_nnreal_eq_zero_lem (t • w) ((2 * t) • y)).1
    rw [aux_eq_lem_12444 hm, aux_eq_lem_12444 ha] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (dist_le_of_nnreal_lem_12 y u t)
  have h_step_13095 : dist m a' ^ 2 ≤ (t : ℝ) ^ 2 * aux_sym_1531 ^ 2 := by
    have h := (v.dist_nnreal_eq_zero_lem (t • w) ((2 * t) • u)).1
    rw [aux_eq_lem_12444 hm, aux_eq_lem_12444 ha'] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (dist_le_of_nnreal_lem_72 y u t)
  have aux_sym_9233 : dist a a' = 2 * t * aux_sym_1531 := by
    have h := hiso (2 * t)
    push_cast at h
    exact h
  have h_step_6520 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := aux_sym_3431 a a' (1 / 2)
  have hmp : dist m p = 0 := by
    have h := dist_le_lem_306 a a' m h_step_6520
    rw [aux_sym_9233] at h
    have h0 : dist m p ^ 2 ≤ 0 := aux_le_lem_2633 h aux_sym_10627 h_step_13095
    have hsq : dist m p ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have h_step_28011 : m = p := dist_eq_zero.mp hmp
  have hnp := dist_le_lem_306 a a' n h_step_6520
  rw [show aux_sym_3431 a a' (1 / 2) = m from h_step_28011.symm, aux_sym_9233] at hnp
  have hba := (v.dist_eq_zero_lem_4 ((2 * t) • y) ((2 * t) • y)).2 n hn
  have h_step_26421 := (v.dist_eq_zero_lem_4 ((2 * t) • u) ((2 * t) • u)).2 n hn
  have hby : v.b ((2 * t) • y) n = (2 * t : ℝ≥0) * v.b y n := by
    have := v.aux_sym_1544 (2 * t) 0 y n
    rwa [aux_sym_6440.aux_eq_lem_6083] at this
  have hbu : v.b ((2 * t) • u) n = (2 * t : ℝ≥0) * v.b u n := by
    have := v.aux_sym_1544 (2 * t) 0 u n
    rwa [aux_sym_6440.aux_eq_lem_6083] at this
  rw [aux_eq_lem_12444 ha, aux_sym_10020.aux_eq_lem_14871, hby] at hba
  rw [aux_eq_lem_12444 ha', aux_sym_10020.aux_eq_lem_14871, hbu] at h_step_26421
  push_cast at hba h_step_26421
  have hD0 := aux_sym_10020.dist_lem y u
  have hW := aux_sym_10020.aux_eq_lem_15214 y u
  rw [← h_step_21501] at hW
  have aux_sym_5369 : dist n m ^ 2 ≤ dist n AuxNs423.o ^ 2 + (t : ℝ) ^ 2 * aux_sym_2804 w ^ 2 -
      2 * t * (v.b y n + v.b u n) := aux_le_lem_7032 hnp hba h_step_26421 hD0 hW
  have hvm : v.aux_sym_10069 m = 0 := (v.dist_nnreal_eq_zero_lem (t • w) (t • w)).2.1
  have h_step_47025 := dist_le_lem_36 v hw hn hvm
  have aux_sym_934 := (v.dist_eq_zero_lem_4 w (t • w)).1
  rw [aux_eq_lem_12444 hw, aux_eq_lem_12444 hm, aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.aux_sym_2604] at aux_sym_934
  have aux_sym_4354 : (t : ℝ) * aux_sym_2804 w ^ 2 - v.b w n ≤ aux_sym_2804 w * dist n m := by
    have := (abs_le.mp h_step_47025).1
    linarith
  have aux_sym_10335 := v.dist_le_lem_175 w n
  rw [aux_eq_lem_12444 hw] at aux_sym_10335
  have hr0 := aux_sym_10020.aux_sym_6881 w
  have aux_sym_6653 : 0 ≤ dist n m := dist_nonneg
  rcases hr0.lt_or_eq with hr | hr
  · have h_step_37854 : 0 ≤ (t : ℝ) * aux_sym_2804 w ^ 2 - v.b w n := by
      have := (abs_le.mp aux_sym_10335).2
      linarith
    have h1 : ((t : ℝ) * aux_sym_2804 w ^ 2 - v.b w n) ^ 2 ≤ (aux_sym_2804 w * dist n m) ^ 2 := pow_le_pow_left₀ h_step_37854 aux_sym_4354 2
    exact aux_le_lem_8507 hr h1 aux_sym_5369
  · have hB : v.b w n = 0 := by
      rw [← hr, zero_mul] at aux_sym_10335
      exact abs_nonpos_iff.mp aux_sym_10335
    rw [← hr] at aux_sym_5369
    rw [hB]
    nlinarith [sq_nonneg (dist n m)]

theorem le_of_dist_nnreal_lem_14 {y u : aux_sym_6440 𝔏} (hy : y.aux_sym_181 = 0) (hu : u.aux_sym_181 = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.aux_sym_344 (t • y)) (v.aux_sym_344 (t • u)) = t * dist y u) {n : v.T.toAuxStruct262.X}
    (hn : v.aux_sym_10069 n = 0) : v.b y n + v.b u n ≤ v.b (y ⊞₂ u) n := by
  by_contra hlt
  push_neg at hlt
  set δ := v.b y n + v.b u n - v.b (y ⊞₂ u) n with hδ
  have aux_sym_6035 : 0 < δ := by rw [hδ]; linarith
  set N := dist n AuxNs423.o
  set r := aux_sym_2804 (y ⊞₂ u)
  have aux_sym_6804 : 0 ≤ N := dist_nonneg
  have hr0 : 0 ≤ r := aux_sym_10020.aux_sym_6881 _
  set T : ℝ := N / r + N ^ 2 / δ + 1
  have aux_sym_9572 : 1 ≤ T := by
    have : 0 ≤ N / r := div_nonneg aux_sym_6804 hr0
    have : 0 ≤ N ^ 2 / δ := div_nonneg (sq_nonneg N) aux_sym_6035.le
    linarith
  have aux_sym_4786 : (0 : ℝ) ≤ T := by linarith
  have hA : r * N ≤ T * r ^ 2 := by
    rcases hr0.lt_or_eq with hr | hr
    · have h1 : N / r * r ^ 2 = r * N := by field_simp
      have h2 : 0 ≤ (N ^ 2 / δ + 1) * r ^ 2 := by
        have : 0 ≤ N ^ 2 / δ := div_nonneg (sq_nonneg N) aux_sym_6035.le
        positivity
      nlinarith
    · rw [← hr]; simp
  have aux_sym_5024 := dist_le_of_nnreal_lem_44 v hy hu hiso hn ⟨T, aux_sym_4786⟩ (by show (0 : ℝ) < T; linarith) hA
  change 2 * T * δ ≤ N ^ 2 at aux_sym_5024
  have h_step_37660 : N ^ 2 / δ * δ = N ^ 2 := by field_simp
  have : 2 * T * δ ≥ 2 * (N ^ 2 / δ + 1) * δ := by
    have : N / r * δ ≥ 0 := mul_nonneg (div_nonneg aux_sym_6804 hr0) aux_sym_6035.le
    nlinarith
  nlinarith [sq_nonneg N]

theorem dist_eq_zero_lem_6 {x u u' : aux_sym_6440 𝔏} (hx : x.aux_sym_181 = 0) (hu : u.aux_sym_181 = 0) (hu' : u'.aux_sym_181 = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : dist (v.aux_sym_344 u) (v.aux_sym_344 u') = dist u u') (hip : aux_sym_6129 x u + aux_sym_6129 x u' = 0) :
    aux_sym_3781 v u x = 0 ∧ dist (v.aux_sym_344 x) (v.aux_sym_344 u) = dist x u := by
  have e1 := aux_sym_10020.aux_lem_27896 u u u'
  have e2 := aux_sym_10020.aux_lem_27896 u' u u'
  have aux_sym_7858 := aux_sym_10020.aux_eq_lem_15214 u u'
  rw [hsum, aux_sym_10020.aux_eq_zero_lem_235] at e1 e2
  rw [hsum, aux_sym_10020.aux_eq_zero_lem_2150] at aux_sym_7858
  rw [aux_sym_10020.aux_sym_2604] at e1
  rw [aux_sym_10020.aux_sym_2604, aux_sym_10020.aux_sym_876 u' u] at e2
  have r1 : aux_sym_2804 u ^ 2 = - aux_sym_6129 u u' := by nlinarith
  have r2 : aux_sym_2804 u' ^ 2 = - aux_sym_6129 u u' := by nlinarith
  have hD := aux_sym_10020.dist_lem u u'
  have h_step_6520 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := aux_sym_3431 (v.aux_sym_344 u) (v.aux_sym_344 u') (1 / 2)
  have aux_sym_9255 : dist AuxNs423.o p = 0 := by
    have h := dist_le_lem_306 (v.aux_sym_344 u) (v.aux_sym_344 u') AuxNs423.o h_step_6520
    rw [dist_comm AuxNs423.o (v.aux_sym_344 u), dist_comm AuxNs423.o (v.aux_sym_344 u'), v.dist_eq_lem_21, v.dist_eq_lem_21,
      aux_eq_lem_12444 hu, aux_eq_lem_12444 hu', hiso] at h
    have h0 : dist AuxNs423.o p ^ 2 ≤ 0 := by nlinarith
    have hsq : dist AuxNs423.o p ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have hpo : p = AuxNs423.o := (dist_eq_zero.mp aux_sym_9255).symm
  have aux_sym_7077 := dist_le_lem_306 (v.aux_sym_344 u) (v.aux_sym_344 u') (v.aux_sym_344 x) h_step_6520
  rw [show aux_sym_3431 (v.aux_sym_344 u) (v.aux_sym_344 u') (1 / 2) = AuxNs423.o from hpo, v.dist_eq_lem_21, aux_eq_lem_12444 hx, hiso] at aux_sym_7077
  have hs' : dist (v.aux_sym_344 x) (v.aux_sym_344 u') ^ 2 ≤ dist x u' ^ 2 := by
    have h := (v.dist_nnreal_eq_zero_lem x u').1
    rw [aux_eq_lem_12444 hx, aux_eq_lem_12444 hu'] at h
    exact pow_le_pow_left₀ dist_nonneg h 2
  have hs : dist (v.aux_sym_344 x) (v.aux_sym_344 u) ≤ dist x u := by
    have h := (v.dist_nnreal_eq_zero_lem x u).1
    rwa [aux_eq_lem_12444 hx, aux_eq_lem_12444 hu] at h
  have hxu := aux_sym_10020.dist_lem x u
  have h_step_20422 := aux_sym_10020.dist_lem x u'
  have aux_sym_8976 : dist x u ^ 2 ≤ dist (v.aux_sym_344 x) (v.aux_sym_344 u) ^ 2 := by nlinarith
  have heq : dist (v.aux_sym_344 x) (v.aux_sym_344 u) = dist x u := by
    have h0 : 0 ≤ dist (v.aux_sym_344 x) (v.aux_sym_344 u) := dist_nonneg
    have h1 : 0 ≤ dist x u := dist_nonneg
    nlinarith [sq_nonneg (dist (v.aux_sym_344 x) (v.aux_sym_344 u) - dist x u)]
  refine ⟨?_, heq⟩
  have hb := (v.dist_eq_zero_lem_4 u u).2 (v.aux_sym_344 x) (v.dist_nnreal_eq_zero_lem x x).2.1
  rw [v.dist_eq_lem_21, aux_eq_lem_12444 hx, aux_eq_lem_12444 hu, heq] at hb
  have hnn := aux_le_lem_10636 v hu hx
  have hc := aux_sym_10020.aux_sym_876 x u
  unfold aux_sym_3781 at hnn ⊢
  apply le_antisymm _ hnn
  nlinarith

theorem dist_eq_zero_of_nnreal_lem_2 {x u u' : aux_sym_6440 𝔏} (hx : x.aux_sym_181 = 0) (hu : u.aux_sym_181 = 0) (hu' : u'.aux_sym_181 = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.aux_sym_344 (t • u)) (v.aux_sym_344 (t • u')) = t * dist u u')
    (hip : aux_sym_6129 x u + aux_sym_6129 x u' = 0) :
    aux_sym_3781 v u x = 0 ∧ dist (v.aux_sym_344 x) (v.aux_sym_344 u) = dist x u := by
  have h1 := hiso 1
  simp only [one_smul, NNReal.coe_one, one_mul] at h1
  exact dist_eq_zero_lem_6 v hx hu hu' hsum h1 hip

theorem aux_lem_17363 {x u u' : aux_sym_6440 𝔏} (hx : x.aux_sym_181 = 0) (hu : u.aux_sym_181 = 0) (hu' : u'.aux_sym_181 = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.aux_sym_344 (t • u)) (v.aux_sym_344 (t • u')) = t * dist u u')
    (hip : aux_sym_6129 x u + aux_sym_6129 x u' = 0) {n : v.T.toAuxStruct262.X} (hn : v.aux_sym_10069 n = 0) :
    v.b x n + v.b u n ≤ v.b (x ⊞₂ u) n := by
  refine le_of_dist_nnreal_lem_14 v hx hu (fun t => ?_) hn
  have htx : (t • x).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hx, mul_zero]
  have htu : (t • u).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hu, mul_zero]
  have h_step_41489 : (t • u').aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hu', mul_zero]
  have hs : t • u ⊞₂ t • u' = 0 := by rw [← aux_sym_10020.aux_sym_7451, hsum, aux_sym_10020.eq_zero_of_nnreal_lem]
  have hi : dist (v.aux_sym_344 (t • u)) (v.aux_sym_344 (t • u')) = dist (t • u) (t • u') := by
    rw [hiso t, aux_sym_10020.dist_eq_of_nnreal_lem]
  have hp : aux_sym_6129 (t • x) (t • u) + aux_sym_6129 (t • x) (t • u') = 0 := by
    rw [aux_sym_10020.aux_sym_3973, aux_sym_10020.aux_sym_3973, ← mul_add, hip, mul_zero]
  rw [(dist_eq_zero_lem_6 v htx htu h_step_41489 hs hi hp).2, aux_sym_10020.dist_eq_of_nnreal_lem]

theorem aux_lem_12011 {x u u' y : aux_sym_6440 𝔏} (hx : x.aux_sym_181 = 0) (hu : u.aux_sym_181 = 0) (hu' : u'.aux_sym_181 = 0) (hy : y.aux_sym_181 = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.aux_sym_344 (t • u)) (v.aux_sym_344 (t • u')) = t * dist u u')
    (hip : aux_sym_6129 x u + aux_sym_6129 x u' = 0) :
    v.b y (v.aux_sym_344 x) + aux_sym_6129 y u ≤ v.b y (v.aux_sym_344 (x ⊞₂ u)) := by
  have h0 := (dist_eq_zero_of_nnreal_lem_2 v hx hu hu' hsum hiso hip).1
  have h := aux_le_lem_6957 v hy hx hu
  rw [h0, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

end aux_sym_9833
