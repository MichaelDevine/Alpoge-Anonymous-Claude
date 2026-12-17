import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation92
import Proofs.MvPolynomial.MvpolyPolyMatrixEq81
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem17
import Proofs.Convex.ConvexMvpolyMatrix10
import Proofs.Matrix.MatrixFinrankSubmodule45
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff4
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.aux_sym_6650
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.K aux_sym_6671.aux_sym_5162.Q Filter Topology
open aux_sym_7836 (AuxNs5604 aux_sym_225)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open W (aux_sym_1830 AuxNs21 aux_sym_8415)
open aux_sym_6966.Q (of_complex_lem_918 aux_le_lem_9233 aux_le_lem_6131 aux_sym_781)
variable {D : AuxStruct54} {C : D.AuxNs171} {p d k : ℕ} {α β : aux_sym_5046 D.n ℚ} {f : aux_sym_3583 D.n ℝ → ℂ} {x y y' : aux_sym_3583 D.n ℝ} {v v' : AuxNs5604 p}

theorem aux_lem_21712 {a : ℂ} (h : IsIntegral ℤ a) : ∃ B, aux_sym_1830 B a := by
  obtain ⟨P, m, e⟩ := id h
  obtain ⟨b, hb⟩ := ((P.rootSet_finite ℂ).image norm).bddAbove
  exact ⟨b, h, fun σ => (hb ⟨_, (Polynomial.mem_rootSet_of_ne m.ne_zero).2 ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom a P).trans
    ((congrArg σ e).trans (map_zero σ))), rfl⟩).trans (by linarith [_root_.Real.add_one_le_exp b])⟩
theorem aux_sym_299 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9575 : F.AuxNs4347) (C : D.AuxNs171) : aux_sym_6966.aux_sym_9507 C := by
  obtain ⟨y, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (aux_sym_1033 D).2.2 ⊤ D.y₀ ⟨aux_sym_10665.P.aux_sym_4150, fun _ _ _ _ => trivial, L.aux_lem_29828⟩⟩
  have n := (C.base 3 three_pos dvd_rfl).1.model.ne y cm.1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 n
  choose a a0 ha using fun i => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1
    (aux_sym_2902.AuxStruct26.aux_lem_6553 aux_sym_1524 aux_sym_1033 aux_sym_9575 C three_pos dvd_rfl cm i j))).exists_integral_multiple
  choose B hB using fun i => aux_lem_21712 (a := (∏ i, a i : ℤ) / C.θ 3 y j * C.θ 3 y i) (by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    convert (ha i).zsmul c using 1
    rw [e, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring)
  obtain ⟨b, hb⟩ := (Set.finite_range B).bddAbove
  exact ⟨y, cm.1, b, n, _, div_ne_zero (Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => a0 i)) hj,
    fun i => W.aux_sym_3091.mono (hB i) (hb ⟨i, rfl⟩)⟩
theorem aux_sym_8363 (v : AuxNs5604 p) (d0 : 0 < d) (h : d < p) : v.ν d = 1 := by
  have i : ∀ a : ℤ, v.ν a ≤ 1 := fun a => aux_le_lem_6131 v isIntegral_algebraMap
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_of_lt_prime d0.ne' h v.hp.1))
  have := v.aux_sym_2268 (a * p) (b * d)
  rw [show (a * p + b * d : ℂ) = 1 by exact_mod_cast e, map_one, map_mul, map_mul, v.hp.2] at this
  refine (i d).antisymm ((le_max_iff.1 this).elim (fun q => absurd q (mul_lt_one_of_nonneg_of_lt_one_right (i a) (by positivity)
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt))).not_ge) fun q => q.trans (mul_le_of_le_one_left (v.ν.nonneg _) (i b)))
theorem aux_sym_1049 (aux_sym_8675 : aux_sym_7188.complexDef_243) (v : AuxNs5604 p) (h : D.aux_sym_8435 f) {A : ℝ} (b : ∀ y ∈ D.X, v.ν (f y) ≤ A) (m : y ∈ D.X) (m' : y' ∈ D.X) : f y = f y' := by
  obtain ⟨β, hβ⟩ := (aux_sym_8675 D).1
  obtain ⟨cd, c⟩ := aux_sym_7188.K.ex aux_sym_8675 hβ
  rcases (c.aux_sym_5420 h).is_constant_or_isOpen c.aux_sym_3836.isPreconnected with ⟨w, e⟩ | o
  · rw [← (c.inv y m).2, ← (c.inv y' m').2]; exact (e _ (c.inv y m).1).trans (e _ (c.inv y' m').1).symm
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℂ)⁻¹) (by
    rw [norm_inv, Complex.norm_natCast]; exact inv_lt_one_of_one_lt₀ p1)).const_add (f y)
  obtain ⟨n, ⟨z, aux_sym_7014, aux_sym_619⟩, q⟩ := ((t.eventually ((o _ le_rfl c.op).mem_nhds ⟨_, (c.inv y m).1, by
    simp only [(c.inv y m).2, add_zero]⟩)).and ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_gt_atTop (A + A))).exists
  have := v.ν.sub_le_add (f (aux_sym_7188.aux_sym_283 D β z)) (f y)
  rw [show f _ = _ from aux_sym_619, add_sub_cancel_left, map_pow, map_inv₀, v.hp.2, inv_inv, ← show f _ = _ from aux_sym_619] at this
  exact absurd (this.trans (add_le_add (b _ (c.mem z aux_sym_7014).1) (b y m))) q.not_ge
theorem aux_sym_2745 (aux_sym_8675 : aux_sym_7188.complexDef_243) (h : D.aux_sym_8435 f) {A : ℝ} {n : ℕ} (b : ∀ y ∈ D.X, v.ν (f y) * aux_sym_225 C v y ^ n ≤ A) (m : y ∈ D.X) (m' : y' ∈ D.X) :
    v.ν (f y) * aux_sym_225 C v y ^ n ≤ v.ν (f y') * aux_sym_225 C v y' ^ n := by
  obtain ⟨-, i, e⟩ := aux_lem_9971 (C := C) v m
  have l : ∀ y, v.ν (f y * C.θ 3 y i ^ n) ≤ v.ν (f y) * aux_sym_225 C v y ^ n := fun y => by
    rw [map_mul, map_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.ν.nonneg _) (aux_le_lem_2832 v y i) _) (v.ν.nonneg _)
  rw [e, ← map_pow, ← map_mul, aux_sym_1049 aux_sym_8675 v (f := fun y => f y * C.θ 3 y i ^ n) ((aux_sym_7188.K.aux_decl_241 D).mul_mem h ((aux_sym_7188.K.aux_decl_241 D).pow_mem
    ((C.base 3 three_pos dvd_rfl).1.aux_sym_5811 i).1 n)) (fun y q => (l y).trans (b y q)) m m']
  exact l y'
theorem aux_decl_581 (aux_sym_8675 : aux_sym_7188.complexDef_243) (h : D.aux_sym_8435 f) {R : aux_sym_3583 D.n ℝ → ℝ} {A δ : ℝ} {e e' : ℕ} (δ0 : 0 < δ) (b : ∀ y ∈ D.X, 0 < R y ∧ R y ≤ A ∧ 1 ≤ A * R y ∧
    δ * (v.ν (f y) * R y * aux_sym_225 C v y ^ e) ≤ aux_sym_225 C v y ^ e' ∧ δ * aux_sym_225 C v y ^ e' ≤ v.ν (f y) * R y * aux_sym_225 C v y ^ e) (m : y ∈ D.X) (m' : y' ∈ D.X) :
    δ ^ 2 * R y ≤ R y' := by
  have n := fun y q (l : ℕ) => pow_pos (aux_lem_9971 (C := C) (x := y) v q).1 l
  have aux_sym_2105 := (b y m).1.trans_le (b y m).2.1
  have r := (b y m).1
  have r' := (b y' m').1
  have can : ∀ {a b c : ℝ}, 0 < c → a * c ≤ b * c → a ≤ b := fun h k => le_of_mul_le_mul_right k h
  rcases le_total e' e with i | i <;> obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le i <;> simp only [pow_add] at b
  · have c : ∀ y ∈ D.X, δ * (v.ν (f y) * aux_sym_225 C v y ^ l * R y) ≤ 1 ∧ δ ≤ v.ν (f y) * aux_sym_225 C v y ^ l * R y := fun y q =>
      ⟨can (n y q e') (by linarith [(b y q).2.2.2.1]),
        can (n y q e') (by linarith [(b y q).2.2.2.2])⟩
    have k := aux_sym_2745 aux_sym_8675 h (A := A / δ) (fun y q => (le_div_iff₀ δ0).2 (by
      nlinarith [mul_le_mul_of_nonneg_left (c y q).1 aux_sym_2105.le, mul_le_mul_of_nonneg_left (b y q).2.2.1
        (mul_nonneg (mul_nonneg (v.ν.nonneg (f y)) (n y q l).le) δ0.le)])) m' m
    nlinarith [mul_le_mul_of_nonneg_left ((c y' m').2.trans (mul_le_mul_of_nonneg_right k r'.le)) (mul_pos δ0 r).le,
      mul_le_mul_of_nonneg_right (c y m).1 r'.le]
  · have aux_sym_1305 : ∀ y ∈ D.X, f y ≠ 0 := fun y q z => by
      have := (b y q).2.2.2.2
      rw [z, map_zero, zero_mul, zero_mul] at this
      exact this.not_gt (mul_pos δ0 (mul_pos (n y q _) (n y q _)))
    have c : ∀ y ∈ D.X, δ * R y ≤ v.ν (f y)⁻¹ * aux_sym_225 C v y ^ l ∧ δ * (v.ν (f y)⁻¹ * aux_sym_225 C v y ^ l) ≤ R y := fun y q => by
      have := v.ν.pos (aux_sym_1305 y q)
      rw [map_inv₀, le_inv_mul_iff₀ this, mul_left_comm δ, inv_mul_le_iff₀ this]
      exact ⟨can (n y q e) (by linarith [(b y q).2.2.2.1]),
        can (n y q e) (by linarith [(b y q).2.2.2.2])⟩
    obtain ⟨β, hβ⟩ := (aux_sym_8675 D).1
    obtain ⟨cd, o⟩ := aux_sym_7188.K.ex aux_sym_8675 hβ
    have k := aux_sym_2745 aux_sym_8675 (f := fun y => (f y)⁻¹) (o.aux_sym_5811.2 ((o.aux_sym_5811.1 h).inv fun z q => aux_sym_1305 _ (o.mem z q).1)) (A := A / δ)
      (fun y q => (le_div_iff₀' δ0).2 ((c y q).2.trans (b y q).2.1)) m m'
    rw [pow_two, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((c y m).1.trans k) δ0.le).trans (c y' m').2

variable (C v k α y) in
def aux_sym_6930 : ℝ := aux_sym_225 C v (aux_sym_79 α y) / (v.ν (D.aux_sym_9256 (aux_decl_38 α) y) ^ k * aux_sym_225 C v y)
variable (cn : aux_sym_10665.auxDef_10560)
include cn
theorem aux_lt_lem_7 (h : aux_sym_10430 D D d α) (m : y ∈ D.X) : 0 < v.ν (D.aux_sym_9256 (aux_decl_38 α) y) ^ k * aux_sym_225 C v y :=
  mul_pos (pow_pos (v.ν.pos (aux_ne_zero_lem_419 cn h m).1) k) (aux_lem_9971 v m).1
theorem aux_le_lem_267 (h : aux_sym_10430 D D d α) (m : y ∈ D.X) : (∀ i, v.ν (Q.aux_sym_273 k α (C.θ 3 · i) y) / aux_sym_225 C v y ≤ aux_sym_6930 C k α y v) ∧
    ∃ i, aux_sym_6930 C k α y v = v.ν (Q.aux_sym_273 k α (C.θ 3 · i) y) / aux_sym_225 C v y := by
  simp only [Q.aux_sym_273, map_div₀, map_pow, div_div, aux_sym_6930]
  exact ⟨fun i => div_le_div_of_nonneg_right (aux_le_lem_2832 v _ i) (aux_lt_lem_7 cn h m).le,
    (aux_lem_9971 v (x := aux_sym_79 α y) (h.2.1.2 y m)).2.imp fun i e => by rw [e]⟩
theorem aux_lt_lem_213 (h : aux_sym_10430 D D d α) (m : y ∈ D.X) : 0 < aux_sym_6930 C k α y v := div_pos (aux_lem_9971 v (h.2.1.2 y m)).1 (aux_lt_lem_7 cn h m)
theorem aux_sym_638 (h : aux_sym_10430 D D d α) (h' : aux_sym_10430 D D d β) (m : y ∈ D.X) (m' : x ∈ D.X) (e : ∀ i j, v.ν (Q.aux_sym_273 k α (C.θ 3 · i) y / C.θ 3 y j) =
    v'.ν (Q.aux_sym_273 k β (C.θ 3 · i) x / C.θ 3 x j)) : aux_sym_6930 C k α y v ≤ aux_sym_6930 C k β x v' := by
  simp only [map_div₀] at e
  obtain ⟨i, a⟩ := (aux_le_lem_267 (C := C) (k := k) (v := v) cn h m).2
  obtain ⟨b, i', a'⟩ := aux_le_lem_267 (C := C) (k := k) (v := v') cn h' m'
  obtain ⟨-, j, c⟩ := aux_lem_9971 (C := C) v' m'
  have := aux_lt_lem_213 (C := C) (k := k) (v := v') cn h' m'
  rw [a', c, ← e] at this
  rw [a]
  refine le_trans (div_le_div_of_nonneg_left (v.ν.nonneg _) ((v.ν.nonneg _).lt_of_ne fun z => ?_) (aux_le_lem_2832 v y j)) (e i j ▸ c ▸ b i)
  rw [← z, div_zero] at this; exact this.false
theorem aux_sym_2926 (sl : aux_sym_2902.SL) (aux_sym_10648 : auxDef_3111) (w : AuxStruct23.aux_sym_7418 D 3 (C.θ 3) k) (h : aux_sym_10430 D D d α) : ∃ A, ∀ y ∈ D.X, aux_sym_6930 C k α y v ≤ A ∧ 1 ≤ A * aux_sym_6930 C k α y v := by
  have u : ∀ α, aux_sym_10430 D D d α → ∃ A, ∀ y ∈ D.X, aux_sym_6930 C k α y v ≤ A := fun α h => by
    obtain ⟨M, m, s⟩ := (sl D _ (aux_lem_9989 h)).1 3 three_pos
    choose c c0 hc using fun i => ((aux_sym_10648 D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (Q.aux_sym_273 k α (C.θ 3 · i))).2
      (by rw [mul_one]; exact aux_lem_14267 (s k _ (aux_lem_5866 w i)) (dvd_mul_right _ _))
    obtain ⟨A, a⟩ := (Set.finite_range fun i => (v.ν (c i))⁻¹).bddAbove
    refine ⟨A, fun y q => (aux_le_lem_267 cn h q).2.elim fun i e => e.trans_le (le_trans ?_ (a ⟨i, rfl⟩))⟩
    rw [div_le_iff₀ (aux_lem_9971 v q).1, le_inv_mul_iff₀ (v.ν.pos (c0 i)), ← map_mul, ← pow_one (aux_sym_225 C v y)]
    exact (hc i).2.1 y q
  obtain ⟨A, a⟩ := u α h
  obtain ⟨B, b⟩ := u _ (aux_lem_33225 h)
  refine ⟨max A B, fun y q => ⟨(a y q).trans (le_max_left _ _), le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    ((b (aux_sym_79 α y) (h.2.1.2 y q)).trans (le_max_right _ _)) (aux_lt_lem_213 cn h q).le)⟩⟩
  have c := congrArg (v.ν · ^ k) ((aux_ne_zero_lem_419 cn h q).2 α⁻¹)
  simp only [aux_eq_lem_14076 h, aux_eq_lem_8533, aux_sym_10665.P.aux_eq_lem_13875 cn q, map_one, one_pow, map_mul, mul_pow] at c
  rw [aux_sym_6930, aux_sym_6930, ← aux_lem_12298, aux_eq_lem_14076 h, aux_lem_7875, div_mul_div_comm, mul_mul_mul_comm, ← c, one_mul, mul_comm,
    div_self (mul_pos (aux_lem_9971 v (x := aux_sym_79 α y) (h.2.1.2 y q)).1 (aux_lem_9971 v q).1).ne']
omit cn in
theorem aux_sym_3262 (fn : auxDef_5492) {τ x' u u' B} (h : aux_sym_10430 D D d β) (b : aux_sym_7836.aux_sym_3395 B = (d : ℚ) • β) (m : C.AuxNs1714 τ y x u) (m' : C.AuxNs1714 τ (aux_sym_79 β y) x' u') :
    ∃ α A, aux_sym_10430 D D d α ∧ aux_sym_5838 u u' β α ∧ aux_sym_7836.aux_sym_3395 A = (d : ℚ) • α ∧ ∀ N, 0 < N → aux_sym_2711 N (u' N * B) (A * u N) := by
  have co : ∀ {τ y x u}, C.AuxNs1714 τ y x u → aux_sym_2902.AuxNs6696 u := fun m => (C.wf _ _ _ _ m).2.2.2.1
  have aux_sym_1850 : ∀ {y x u}, C.AuxNs1714 τ y x u → ∃ w, aux_sym_2902.AuxNs6696 w ∧ aux_sym_2902.aux_sym_41 u * aux_sym_2902.aux_sym_41 w = 1 := fun m => (C.inv _ _ _ _ m).imp fun w k =>
    ⟨co k.1, mul_eq_one_comm.1 ((aux_sym_2902.aux_eq_lem_308 _ _).symm.trans ((aux_sym_2902.aux_sym_3133 k.2).trans aux_sym_2902.aux_lem_25729))⟩
  have it : ∀ {y x u y' x' u' α β B}, C.AuxNs1714 τ y x u → C.AuxNs1714 τ y' x' u' → aux_sym_2902.aux_sym_41 u' * aux_sym_2902.aux_sym_7848 β = aux_sym_2902.aux_sym_7848 α * aux_sym_2902.aux_sym_41 u → aux_sym_7836.aux_sym_3395 B = (d : ℚ) • β →
      ∃ A, aux_sym_7836.aux_sym_3395 A = (d : ℚ) • α := fun {_ _ _ _ _ _ _ _ B} m m' l b => by
    obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_1850 m
    exact (aux_sym_2902.aux_eq_lem_8362 (((co m').mul (.const B)).mul aux_sym_3055) (by
      rw [aux_sym_2902.aux_eq_lem_308, aux_sym_2902.aux_eq_lem_308, aux_sym_2902.aux_lem_10617, show aux_sym_2902.aux_sym_3395 B = _ from b, map_smul, map_smul, mul_smul_comm, l, smul_mul_assoc, mul_assoc, aux_sym_2416,
        mul_one])).imp fun _ => Eq.symm
  obtain ⟨α, a1, a2, -⟩ := fn D D C C τ β y x x' u u' h.2.1 m m'
  obtain ⟨α', c1, c2, -⟩ := fn D D C C τ β⁻¹ (aux_sym_79 β y) x' x u' u (aux_lem_33225 h).2.1 m' (show C.AuxNs1714 τ (aux_sym_79 β⁻¹ (aux_sym_79 β y)) x u by
    rwa [← aux_lem_12298, aux_eq_lem_14076 h, aux_lem_7875])
  have l := (aux_sym_2902.aux_iff_lem_888 (co m) (co m')).1 a2
  have l' := (aux_sym_2902.aux_iff_lem_888 (co m') (co m)).1 c2
  obtain ⟨w, -, aux_sym_2416⟩ := aux_sym_1850 m'
  have e : α * α' = 1 := aux_sym_2902.aux_lem_8156 (by
    rw [aux_sym_2902.aux_eq_lem_11842, ← mul_one (aux_sym_2902.aux_sym_7848 α'), ← aux_sym_2416, ← mul_assoc (aux_sym_2902.aux_sym_7848 α'), ← l', ← mul_assoc, ← mul_assoc, ← l, mul_assoc (aux_sym_2902.aux_sym_41 u'), ← aux_sym_2902.aux_eq_lem_11842,
      aux_eq_lem_8832 h, aux_sym_2902.aux_eq_lem_885, mul_one, aux_sym_2416])
  obtain rfl := inv_eq_right_inv e
  obtain ⟨A, a⟩ := it m m' l b
  exact ⟨α, A, aux_iff_lem_2089.2 ⟨h.1, e, a1, c1, ⟨A, a⟩, (aux_iff_lem_2089.1 h).2.2.2.2.2.elim fun _ => it m' m l'⟩, a2, a, (aux_sym_2902.aux_iff_lem_1443 (co m) (co m')).2 (by
    rw [show aux_sym_2902.aux_sym_3395 B = _ from b, show aux_sym_2902.aux_sym_3395 A = _ from a, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, l])⟩
theorem aux_sym_8424 (fn : auxDef_5492) (nm : H.AuxNs6120) (w : ∀ i, D.AuxStruct153 3 k fun y => C.θ 3 y i) : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ (τ : ℂ ≃+* ℂ) d β, τ ζ = ζ →
    τ (C.ζ 3) = C.ζ 3 → aux_sym_10430 D D d β → ∃ α, aux_sym_10430 D D d α ∧ ∀ y ∈ D.X, ∃ x ∈ D.X, ∀ i j,
      τ (Q.aux_sym_273 k β (C.θ 3 · i) y / C.θ 3 y j) = Q.aux_sym_273 k α (C.θ 3 · i) x / C.θ 3 x j := (nm D C k w).imp fun ζ z => ⟨z.1, fun τ d β t t' h => by
  obtain ⟨B, b⟩ := (aux_iff_lem_2089.1 h).2.2.2.2.1
  have M0 : 0 < 3 * d ^ 2 := mul_pos three_pos (pow_pos h.1 2)
  obtain ⟨x₀, u, m, -⟩ := (C.ex 3 τ three_pos dvd_rfl t').1 _ aux_sym_10665.P.aux_sym_4150
  obtain ⟨A₀, -, l⟩ := C.lin _ _ _ _ _ M0 (dvd_mul_right _ _) m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  have k : ∀ y ∈ D.X, ∃ α A, aux_sym_10430 D D d α ∧ aux_sym_7836.aux_sym_3395 A = (d : ℚ) • α ∧ aux_sym_2711 (3 * d ^ 2) A (u (3 * d ^ 2) * B * u' (3 * d ^ 2)) ∧ ∃ x ∈ D.X, ∀ i j,
      τ (Q.aux_sym_273 k β (C.θ 3 · i) y / C.θ 3 y j) = Q.aux_sym_273 k α (C.θ 3 · i) x / C.θ 3 x j := fun y q => by
    obtain ⟨x, s, s1, s2⟩ := (l y q).1
    obtain ⟨x', r, r1, r2⟩ := (l (aux_sym_79 β y) (h.2.1.2 y q)).1
    obtain ⟨α, A, a1, a2, a3, aux_sym_6438⟩ := aux_sym_3262 fn h b s1 r1
    refine ⟨α, A, a1, a3, ?_, x, (C.wf _ _ _ _ s1).2.1, fun i j => by
      simp only [Q.aux_sym_273, div_div]; exact z.2 τ y x x' s r β α t (aux_lem_9989 h) (aux_lem_9989 a1) s1 r1 a2 i j⟩
    have e1 := aux_sym_2902.aux_lem_1067.1 (aux_sym_6438 _ M0)
    have e2 := aux_sym_2902.aux_lem_1067.1 (i _ M0)
    simp only [Matrix.map_mul, aux_sym_2902.aux_lem_1067.1 s2, aux_sym_2902.aux_lem_1067.1 r2, aux_sym_2902.aux_lem_1067, Matrix.map_one _ (map_zero _) (map_one _)] at e1 e2 ⊢
    rw [e1, mul_assoc, mul_eq_one_comm.1 e2, mul_one]
  obtain ⟨α, A, a1, a2, a3, -⟩ := k _ aux_sym_10665.P.aux_sym_4150
  refine ⟨α, a1, fun y q => ?_⟩
  obtain ⟨α', A', c1, c2, aux_sym_10146, x, aux_sym_10046, aux_sym_4544⟩ := k y q
  obtain ⟨γ, g, rfl⟩ := aux_sym_3679 c1 a1 c2 a2 (aux_sym_2902.aux_lem_30736 aux_sym_10146 (aux_sym_2902.aux_lem_4726 a3))
  exact ⟨x, aux_sym_10046, fun i j => by rw [aux_sym_4544, aux_eq_lem_13237 cn (w i) g a1 aux_sym_10046]⟩⟩

end aux_sym_6671.aux_sym_5162.aux_sym_6650
