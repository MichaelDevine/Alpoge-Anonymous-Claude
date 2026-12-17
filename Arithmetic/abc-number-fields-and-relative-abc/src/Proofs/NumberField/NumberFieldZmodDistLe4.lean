import Proofs.General.AuxLemmas1399
import Proofs.NumberField.NumberFieldMatrixFinrankEq39
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.Matrix.MatrixAlgHomZmodLe
import Proofs.General.CardLe14

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355
open aux_sym_5167.aux_sym_10058.AuxNs4887.AuxNs4321 NumberField aux_sym_349

namespace AuxNs4601
section Pair
variable {A : AuxStruct6} {P : A.aux_sym_7730} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : AuxNs265 P.1}
  {u y z : Fin (K + 2) → (A.aux_sym_81 P).M.F}
  {x z' : (A.aux_sym_81 P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e)
  (hu : ∀ v, dist (u v) (aux_sym_182 v • y v) ≤ 2)
  (hx : dist x (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) u (auxDef_5373 t)) ≤ 1)
include hd hu hx

theorem dist_sum_le_of_zmod_lem_10 {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) (fun v => aux_sym_182 v • z v) (auxDef_5373 t))
      ((∑ v : Fin (K + 2), aux_sym_182 v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), aux_sym_182 v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have aux_sym_10973 := (dist_sum_le_lem_23 (A.aux_sym_81 P).mass P.1 (N := fun v => algHomZmodDef_7 (N v : ZMod P.1))
      (AuxNs2799.aux_injective_lem_13.comp inj) u
    (fun v => aux_sym_182 v • z v) (auxDef_5373 t)).1
  have sum : ∑ v, dist (u v) (aux_sym_182 v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (aux_sym_182 v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have aux_sym_9805 := dist_triangle (u v) (aux_sym_182 v • y v) (aux_sym_182 v • z v)
      rw [aux_sym_10020.dist_eq_of_nnreal_lem] at aux_sym_9805
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (aux_sym_182 v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_eq_lem_825]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (aux_sym_10973.trans sum)) exact).trans_eq
      (by ring))

theorem le_of_zmod_dist_lem_10 (aux_sym_8482 : distNnrealDef_2) {r ρ μ : ℝ} (aux_sym_6612 : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, aux_sym_2804 (y v) = ρ)
    (hz : ∀ v, aux_sym_2804 (z v) = r) (hr : aux_sym_2804 z' = r) (mean : z'.aux_sym_181 = 0)
    (aux_sym_5632 : ∑ v, r * (r - dist (u v) (z v)) - μ ≤
        aux_sym_6129 (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) u (auxDef_5373 t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ aux_sym_2804 x.aux_sym_2728 * r := by
  have hm : aux_sym_4249.aux_sym_127 ((A.aux_sym_81 P).M.Sub Unit) = 1 := (A.aux_sym_81 P).mass
  have aux_sym_4169 := dist_sum_le_lem_9 aux_sym_8482 aux_sym_6612 he hz hy hd hu
  have aux_sym_3679 := dist_le_lem_5 z' (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) u (auxDef_5373 t)) x
  have cs := (abs_le.1 (aux_le_lem_2748 x.aux_sym_2728 z'.aux_sym_2728)).2
  have c₂ := mul_le_mul_of_nonneg_left ((aux_sym_6440.aux_le_lem_2853 hm _).trans_eq hr) (aux_sym_6881 x.aux_sym_2728)
  rw [aux_sym_6440.aux_eq_lem_6867 hm, mean, mul_zero, sub_zero, aux_sym_876] at cs
  rw [hr, dist_comm, aux_sym_876] at aux_sym_3679
  linarith [mul_le_mul_of_nonneg_left hx aux_sym_6612.le]
end Pair

variable {A : AuxStruct6}
theorem aux_eq_lem_12875 (P : A.aux_sym_7730) (y : A.M.F) : A.auxDef_6224 P y.aux_sym_2728 = (A.auxDef_6224 P y).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, AuxStruct6.aux_eq_lem_3563, AuxStruct6.aux_eq_lem_16622]

theorem le_of_dist_lem_10 (P : A.aux_sym_7730) {y y' : A.M.F} {z z' : (A.aux_sym_81 P).M.F} {e : ℝ}
    (h : dist (A.auxDef_6224 P y) z ≤ e)
    (h' : dist (A.auxDef_6224 P y') z' ≤ e) (mean : z.aux_sym_181 = 0) : aux_sym_6129 y.aux_sym_2728 y'.aux_sym_2728 ≤
        aux_sym_6129 z' z + (aux_sym_2804 y.aux_sym_2728 + aux_sym_2804 z') * e := by
  have hm : aux_sym_4249.aux_sym_127 ((A.aux_sym_81 P).M.Sub Unit) = 1 := (A.aux_sym_81 P).mass
  have red := AuxStruct6.aux_le_lem_2150 P y.aux_sym_2728 y'.aux_sym_2728
  have a := dist_le_lem_5 (A.auxDef_6224 P y.aux_sym_2728) (A.auxDef_6224 P y'.aux_sym_2728) z'.aux_sym_2728
  have b := dist_le_lem_5 z'.aux_sym_2728 (A.auxDef_6224 P y.aux_sym_2728) z.aux_sym_2728
  rw [AuxStruct6.aux_eq_lem_7953, aux_sym_876 _ z'.aux_sym_2728] at a
  rw [aux_sym_6440.aux_eq_lem_6867 hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((aux_sym_6440.dist_le_lem_184 hm _ _).trans h') (aux_sym_6881 y.aux_sym_2728)
  have b' := mul_le_mul (aux_sym_6440.aux_le_lem_2853 hm z') ((aux_sym_6440.dist_le_lem_184 hm _ _).trans h) dist_nonneg
      (aux_sym_6881 z')
  rw [← aux_eq_lem_12875] at a' b'
  linarith

theorem aux_lem_10597 {y : A.M.F} {ρ : ℕ} (fin : A.AuxNs1526 y) (aux_sym_5829 : aux_sym_10033.AuxNs2652 y ρ) (hρ : 4 ≤ ρ)
    {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.AuxNs12 ρ (aux_sym_182 v * A.D y) y' ∧ dist y' (aux_sym_182 v • y) ≤ 2 := by
  unfold aux_sym_182
  split_ifs
  · exact ⟨y, ⟨fin, aux_sym_5829, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, aux_sym_3679⟩ := A.dist_le_of_nnreal_lem_53 fin aux_sym_5829.aux_sym_7862 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt
        (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, aux_sym_3679⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem aux_le_lem_447 {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem aux_injective_lem_356 {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k =>
    ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem aux_lem_13916 {s : A.AuxStruct4} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) :
    s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.AuxStruct4) * (Q : A.AuxStruct4) : A.AuxStruct4) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end AuxNs4601

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

variable {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n)

private theorem aux_le_lem_6286 (hU : L.AuxNs220) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2

private theorem aux_le_lem_254 (hU : L.AuxNs220) : 0 ≤ L.J := by
  have hx := aux_le_lem_6286 L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem aux_le_lem_678 (hU : L.AuxNs220) : 3 * L.x ≤ L.J := by
  have hx := aux_le_lem_6286 L hU
  have hH := hU.size.2.2.1
  have h_step_40367 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.aux_sym_9825.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem aux_le_lem_3786 (hU : L.AuxNs220) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold aux_sym_1884.κ₁
  linarith

private theorem aux_le_lem_10118 (hU : L.AuxNs220) : 0 ≤ L.aux_sym_7170 := by
  have := aux_le_lem_254 L hU
  unfold aux_sym_1884.aux_sym_7170
  positivity

private theorem aux_lem_201 (hB : AuxNs5493) (hU : L.AuxNs220) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.AuxStruct4)) a D c) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.AuxStruct4)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := aux_le_lem_254 L hU
    unfold aux_sym_1884.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc

private theorem aux_lem_18855 (P : A.aux_sym_7730) : AuxNs6901 P fun _ _ : Unit => (1 : A.AuxStruct4) := by
  unfold AuxNs6901 AuxNs564
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem aux_le_lem_1182 (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega

private theorem aux_le_lem_10 (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring

private theorem aux_le_lem_100 (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring

private theorem aux_le_lem_2394 (hB : AuxNs5493) (hD : logDef_121) (hU : L.AuxNs220) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ aux_sym_1884.aux_sym_10276 L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.AuxStruct4)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := aux_le_lem_6286 L hU
  have hκ := aux_le_lem_3786 L hU
  induction p with
  | zero =>
    intro _ z j hz _ h_step_38439
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ aux_sym_1884.aux_sym_10276 L.x 0 z := by simp [aux_sym_1884.aux_sym_10276]
    have hb := (hB L hU).1 z (by linarith) (h_step_38439 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact aux_lem_201 L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ h_step_38439
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have h_step_27059 := aux_le_lem_678 L hU
    have aux_sym_5406 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) aux_sym_5406
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((aux_sym_1884.aux_sym_199 z : ℕ) : ℝ) ≤ Real.exp (z / 2) :=
      Nat.floor_le (Real.exp_pos _).le
    have aux_sym_5417 : Real.log (aux_sym_1884.aux_sym_199 z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (aux_sym_1884.aux_sym_199 z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (aux_sym_1884.aux_sym_199 z) ≤ Real.log (Real.exp (z / 2)) :=
            Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have h_step_46413 : 0 ≤ Real.log (aux_sym_1884.aux_sym_199 z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      h_step_38439 z' (by simp only [aux_sym_1884.aux_sym_10276, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j →
        L.Lift (fun _ : Unit => z - Real.log (aux_sym_1884.aux_sym_199 z)) (fun _ _ : Unit => (1 : A.AuxStruct4))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (aux_sym_1884.aux_sym_199 z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (aux_sym_1884.aux_sym_199 z)) i (by linarith) (by linarith)
        fun z' hz' =>
          h_step_38439 z' (by simp only [aux_sym_1884.aux_sym_10276, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have aux_sym_5024 := aux_le_lem_1182 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (aux_le_lem_10 p j)
    have hUc := le_trans (aux_le_lem_100 (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans aux_sym_5024 hUc) ih₁ ih₂
    exact aux_lem_201 L hB hU le_rfl aux_sym_5024 hd

private theorem aux_eq_zero_lem_2142 : aux_sym_3699 (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [aux_sym_3699]

private theorem aux_lem_18430 (k : ℕ) (hk : k < n) :
    aux_sym_3699 (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [aux_sym_3699, Pi.single_apply, Fin.ext_iff]

theorem aux_lem_817 : auxDef_13265 := by
  intro hB hD A n L hU p z hN hp hz hzJ h_step_38439 j hj
  have hx := aux_le_lem_6286 L hU
  have aux_sym_5952 := aux_le_lem_254 L hU
  have h_step_18726 : 0 ≤ z := le_trans (by positivity) hz
  have h_step_19785 := aux_le_lem_10118 L hU
  unfold aux_sym_1884.aux_sym_6479
  rcases Nat.eq_zero_or_pos j with rfl | h_step_32107
  · rw [aux_eq_zero_lem_2142]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.AuxStruct4))).1
      fun P => aux_lem_18855 P
    refine aux_lem_201 L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.aux_sym_7170 := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [aux_lem_18430 k hk]
    have h := aux_le_lem_2394 L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ h_step_38439
    refine aux_lem_201 L hB hU ?_ (aux_le_lem_100 p ⟨k, hk⟩) h
    have aux_sym_11025 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have h_step_9951 : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast h_step_9951
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul aux_sym_11025 hzJ h_step_18726 (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC aux_sym_5952
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have aux_sym_4918 := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z =
        L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold aux_sym_1884.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.aux_sym_7170 =
        ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold aux_sym_1884.aux_sym_7170
      ring
    rw [e1, e2]
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

namespace AuxNs2823

variable {A : AuxStruct6} {n : ℕ}

theorem aux_lem_33131 (U : A.M.Sub Unit) : aux_sym_10033.AuxNs2652 (aux_sym_6440.aux_sym_294 U : A.M.F) 1 := by
  refine ⟨fun a => ?_, aux_sym_6440.aux_eq_lem_13615 U (by norm_num),
    aux_sym_6440.aux_eq_lem_12890 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [aux_sym_6440.aux_sym_4019, h₀, h₁]

theorem nnreal_eq_lem_43 (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.aux_sym_2338 (N : ℝ≥0) 0 y
  rw [aux_sym_6440.aux_eq_lem_6083] at e
  rw [e, NNReal.coe_natCast]

theorem aux_eq_lem_4066 (g : aux_sym_4202) (y : A.M.F) : aux_sym_2804 (A.toAuxStruct53.aux_sym_192 g y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 := by
  have e : (A.toAuxStruct53.aux_sym_192 g y).aux_sym_2728 = A.toAuxStruct53.aux_sym_192 g y.aux_sym_2728 := by
    rw [aux_sym_6440.aux_sym_2728, A.toAuxStruct53.aux_eq_lem_14757]; rfl
  rw [e, aux_sym_10020.aux_sym_2804, aux_sym_10020.aux_sym_2804, ← (A.toAuxStruct53.aux_lem_11934 g).dist_eq y.aux_sym_2728 0,
    A.toAuxStruct53.aux_sym_4690]

end AuxNs2823

namespace aux_sym_190.AuxNs2514
variable {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (h : K.AuxNs2514)
include h

private theorem aux_le_lem_5033 : K.S.aux_sym_9945 ≤ K.D₀ :=
  h.aux_sym_9945.trans ((div_le_self h.aux_lt_lem_956.le (h.aux_le_lem_73 60)).trans h.low.2.2.1)

private theorem aux_lem_6341 {c : ℕ} {y : A.M.F} (hy : K.AuxNs1457 c y) (hc : c ≤ K.Q ^ 200) :
    K.S.AuxNs1402 y := by
  obtain ⟨aux_sym_10730, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have h_step_16186 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.aux_le_lem_9556
  refine ⟨aux_sym_10730, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.aux_lt_lem_780.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.aux_lt_lem_883 200).le h_step_16186) h.aux_lt_lem_780.le
    _ ≤ K.S.aux_sym_9049 := h.low.2.1

private theorem aux_lem_3564 {y : A.M.F} (hy : K.aux_sym_7899 y) : K.S.AuxNs1402 y := by
  obtain ⟨aux_sym_10730, hI, hD⟩ := hy
  have aux_sym_9724 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.fld_374; omega) (by norm_num)
  refine ⟨aux_sym_10730, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.aux_le_lem_42 (by norm_num)) aux_sym_9724)
          h.aux_lt_lem_780.le
    _ ≤ K.S.aux_sym_9049 := h.low.2.1

private theorem aux_lem_20950 (transfer : AuxNs228) : NnrealStruct3 K := by
  have aux_sym_1531 := h.aux_lt_lem_780
  have aux_sym_9724 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have h_step_16186 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.aux_le_lem_9556
  have aux_sym_9945 := h.aux_le_lem_5033
  refine ⟨fun c y hy hc => h.aux_lem_6341 hy hc, ?mid, fun y hy => h.aux_lem_3564 hy, ?mono, ?mv, ?box,
    ?smul, ?aux_sym_5339, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨aux_sym_10730, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' aux_sym_1531.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.aux_lt_lem_883 10).le h_step_16186) aux_sym_1531.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    exact ⟨aux_sym_10730, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) aux_sym_1531.le)⟩
  case mv =>
    intro g y aux_sym_10730
    have hD : A.D (g • y) = A.D y := A.aux_eq_lem_5493 g aux_sym_10730
    refine ⟨hD, AuxNs2823.aux_eq_lem_4066 g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, h_step_12033⟩ := hy
      exact ⟨aux_sym_10730.aux_sym_192 g, AuxNs2793.aux_lem_1490 hI g, hD ▸ h_step_12033⟩
    · obtain ⟨-, hI, h_step_12033⟩ := hy
      exact ⟨aux_sym_10730.aux_sym_192 g, AuxNs2793.aux_lem_1490 hI g, hD ▸ h_step_12033⟩
    · obtain ⟨-, hI, h_step_12033⟩ := hy
      exact ⟨aux_sym_10730.aux_sym_192 g, AuxNs2793.aux_lem_1490 hI g, hD ▸ h_step_12033⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.fld_374; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.aux_lem_6341 hy hc) (h.aux_lem_6341 hy' hc')).1
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    obtain ⟨h_step_11047, hI', hD'⟩ := hy'
    refine ⟨aux_sym_10730.box h_step_11047, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    refine ⟨aux_sym_10730.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [AuxNs2823.nnreal_eq_lem_43, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case aux_sym_5339 =>
    intro y hy
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    refine ⟨aux_sym_10730.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, AuxNs2823.nnreal_eq_lem_43]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨aux_sym_10730, hI, hD⟩ := hy
    exact ⟨aux_sym_10730.2 l, (K.S.aux_sym_8186.box.step y _ l aux_sym_10730 hI).trans hD⟩
  case ind =>
    intro N T x hT aux_sym_8921 hN hx
    have h_step_18414 := h.aux_lem_6341 hx (h.aux_le_lem_971 200)
    obtain ⟨fx, h_step_52395, h_step_14152⟩ := hx
    have aux_sym_4002 : A.AuxNs1526 ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T) := (AuxStruct6.AuxNs1526.aux_sym_294 hT).smul _
    have h_step_33445 : aux_sym_10033.AuxNs2652 ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T : A.M.F) (N * 1) :=
      (AuxNs2823.aux_lem_33131 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have h_step_5413 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.aux_lt_lem_883 9).le aux_sym_1531.le
    have h_step_32482 : A.D ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [AuxNs2823.nnreal_eq_lem_43, A.aux_eq_lem_1792]
      calc (N : ℝ) * -A.aux_sym_377 T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left aux_sym_8921 (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' h_step_5413
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have h_step_43820 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.aux_le_lem_42 (by norm_num)) aux_sym_9724) aux_sym_1531.le
    have h_step_33051 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.aux_le_lem_7539 (i := 0) (j := 10) (by norm_num))
    have h_step_41978 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have h_step_19339 : K.aux_sym_7899 ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T) :=
      ⟨aux_sym_4002, h_step_33445.mono (by rw [mul_one]; exact hN.trans h_step_41978), h_step_32482.trans h_step_43820⟩
    refine ⟨h_step_19339, ?_⟩
    have hB := (transfer K.S x _ h_step_18414 (h.aux_lem_3564 h_step_19339)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ h_step_33051
    refine ⟨fx.box aux_sym_4002, (h_step_52395.box h_step_33445).mono (by omega), ?_⟩
    have aux_sym_918 : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left aux_sym_1531.le (one_le_mul_of_one_le_of_one_le (h.aux_le_lem_73 9) h_step_16186)
    have h_step_46354 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.aux_le_lem_2126 (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e aux_sym_9724) aux_sym_1531.le
    rw [Nat.cast_one, one_mul] at h_step_14152
    linarith
  case zero =>
    refine ⟨AuxStruct6.AuxNs1526.aux_sym_256, by rw [zero_mul]; exact aux_sym_10033.AuxNs2652.aux_sym_256, ?_⟩
    rw [A.aux_lem_13119, Nat.cast_zero, zero_mul]

end aux_sym_190.AuxNs2514

theorem aux_lem_22661 : auxDef_13350 := fun transfer _ _ _ h => h.aux_lem_20950 transfer

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
