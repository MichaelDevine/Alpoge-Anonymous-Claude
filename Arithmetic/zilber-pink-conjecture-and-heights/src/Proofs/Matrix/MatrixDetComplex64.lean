import Proofs.Matrix.MatrixDetTrace60
import Proofs.MvPolynomial.MvpolyMatrixDet245
import Proofs.Matrix.MatrixDetSubmodule45

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxStruct153
open aux_sym_6671 aux_sym_6671.L Matrix Complex Filter Topology Metric
open aux_sym_6671.aux_sym_298 (aux_sym_211)
open aux_sym_6671.aux_sym_298.MatrixDetNs28 (aux_sym_9876)
variable {D : AuxStruct54} (K : aux_sym_2962.AuxStruct76 D) {M b r : ℕ} (k : ℕ) (θ : aux_sym_3583 D.n ℝ → V r) (J : Fin (K.N + 1) → Fin r)

def aux_sym_7879 : aux_sym_3583 D.n ℝ → ℂ := aux_sym_2902.aux_decl_357 K.toAuxStruct68 fun i x => θ x (J i)
def aux_sym_6886 (y : aux_sym_3583 D.n ℝ) : V (r + 1) := Fin.cons (θ y (J 0) ^ (k * (K.N + 1) + 1) / aux_sym_7879 K θ J y ^ k) fun i => θ y i / θ y (J 0)
def aux_sym_106 (y : aux_sym_3583 D.n ℝ) : ℂ := θ y (J 0) * aux_sym_7879 K θ J y ^ k
def aux_decl_268 (i : Fin K.N) (v : Fin K.N → ℂ) : ℂ := θ (K.pt v) (J i.succ) / θ (K.pt v) (J 0)
def aux_sym_4166 (b : ℕ) (y : aux_sym_3583 D.n ℝ) : ℝ := b * (1 + (‖y‖ + ‖aux_sym_6886 K k θ J y‖))
theorem aux_sym_995.pow {N m e : ℕ} {s : AuxStruct23 N} {F : (Fin N → ℂ) → ℂ} (a : aux_sym_995 s m e F) (j : ℕ) : aux_sym_995 s m (e + j) fun v => F v ^ j := by
  simpa using aux_sym_995.aux_decl_100 (Finset.range j) a.1 fun _ => a
theorem aux_sym_8639 {k N b : ℕ} (h : 1 ≤ b) (aux_sym_1352 : k ≤ b) (n : N ≤ b) : k * (N + 1) + 3 ≤ 2 ^ (3 * b) ∧ N + N + N * N + b ≤ 2 ^ (3 * b) ∧
    (b + 2) * b ≤ 2 ^ (3 * b) := by
  have a : (b + 1) ^ 3 ≤ 2 ^ (3 * b) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self 3
  have c := Nat.mul_le_mul aux_sym_1352 (Nat.add_le_add_right n 1)
  have d := Nat.mul_le_mul n n
  have e : (b + 1) ^ 3 = b * b * b + 3 * (b * b) + 3 * b + 1 := by ring
  rw [mul_add b] at c
  rw [add_mul]
  omega
theorem aux_sym_9794 : K.N ≤ D.n := by
  have := rank_mul_le_left K.A K.B
  rw [K.aux_sym_1303.1, rank_one, Fintype.card_fin] at this
  exact this.trans (rank_le_width _)
variable {k θ}
theorem aux_sym_4392 (aux_sym_5355 : aux_sym_298.auxDef_229) (hb : 16 ≤ b) (n : D.n ≤ b) (aux_sym_3824 : aux_sym_2949 D K b) (aux_sym_1352 : k + 1 ≤ b) (aux_sym_4243 : ∀ i, (θ · i) ∈ D.aux_sym_4913)
    (aux_sym_10673 : aux_sym_7879 K θ J ∈ D.aux_sym_4913) (nu : ∀ y ∈ D.X, ‖θ y‖ ≤ aux_sym_9569 b ‖y‖ ∧ 1 ≤ aux_sym_9569 b ‖y‖ * ‖θ y‖) : ∃ s : AuxStruct23 K.N, s.b = b + 1 ∧
      (∀ F, F ∈ s.𝓗 ↔ (fun y => F (K.cd y)) ∈ D.aux_sym_4913) ∧ s.U = {v ∈ K.Ω | aux_sym_106 K (k + 1) θ J (K.pt v) ≠ 0} ∧ s.Z = s.U ∧
      (∀ v, s.h v = aux_sym_106 K (k + 1) θ J (K.pt v) ∧ s.X v = (aux_sym_4166 K (k + 1) θ J b (K.pt v) ^ (b + 1)) ^ 2 ^ (3 * b + 3)) ∧
      (∀ p, aux_sym_995 s 3 0 (· p)) ∧ (∀ i, aux_sym_995 s 3 2 (aux_decl_268 K θ J i)) ∧ (∀ v ∈ s.U, (aux_sym_211 (aux_decl_268 K θ J) v).det ≠ 0) ∧
        aux_sym_995 s 3 (4 * s.b) fun v => (aux_sym_211 (aux_decl_268 K θ J) v).det⁻¹ := by
  obtain ⟨𝓗, h1, h2, h3, h4⟩ := aux_sym_5355 D K.toAuxStruct68
  have N := (aux_sym_9794 K).trans n
  have mem : ∀ f ∈ D.aux_sym_4913, (fun v => f (K.pt v)) ∈ 𝓗 := fun f m => (h1 _).2 (aux_sym_9876 m fun y hy => by rw [(K.bij.2 y hy).2.1])
  have aux_sym_5420 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F K.Ω := fun F m => ((h4 _).1 ((h1 F).1 m).1).congr K.op.1 fun v aux_sym_6589 => by
    show F _ = F _; rw [(K.bij.1 v aux_sym_6589).2]
  have h_step_21921 : (16 : ℝ) ≤ b := by exact_mod_cast hb
  have x1 : ∀ y, (b : ℝ) ≤ aux_sym_4166 K (k + 1) θ J b y ∧ b * (1 + ‖y‖) ≤ aux_sym_4166 K (k + 1) θ J b y ∧ ‖aux_sym_6886 K (k + 1) θ J y‖ ≤ aux_sym_4166 K (k + 1) θ J b y :=
    fun y => by
      have := norm_nonneg y; have := norm_nonneg (aux_sym_6886 K (k + 1) θ J y)
      exact ⟨by rw [aux_sym_4166]; nlinarith, by rw [aux_sym_4166]; nlinarith, by rw [aux_sym_4166]; nlinarith⟩
  have aux_sym_9368 : ∀ y, aux_sym_9569 b ‖y‖ * aux_sym_4166 K (k + 1) θ J b y ≤ aux_sym_4166 K (k + 1) θ J b y ^ (b + 1) ∧ (b : ℝ) ≤ aux_sym_9569 b ‖y‖ := fun y => by
    have := norm_nonneg y
    exact ⟨by rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (x1 y).2.1 _) (by linarith [(x1 y).1]),
      le_trans (by nlinarith) (le_self_pow₀ (by nlinarith) (by omega))⟩
  have aux_sym_9616 : ∀ y, 3 * aux_sym_9569 b ‖y‖ ≤ aux_sym_4166 K (k + 1) θ J b y ^ (b + 1) := fun y => by nlinarith [(x1 y).1, (aux_sym_9368 y).1, (aux_sym_9368 y).2]
  have aux_sym_3452 : ∀ p ∈ K.Ω, ∀ v ∈ closedBall p (3 / aux_sym_4166 K (k + 1) θ J b (K.pt p) ^ (b + 1)),
      v ∈ K.Ω ∧ ‖K.pt v - K.pt p‖ ≤ 1 ∧ ‖v‖ ≤ b + 1 := fun p z v aux_sym_6589 => by
    obtain ⟨g1, g2⟩ := aux_sym_3824.aux_sym_3452 _ (K.bij.1 p z).1
    rw [(K.bij.1 p z).2] at g1 g2
    have := (aux_sym_9368 (K.pt p)).2
    have d : dist v p ≤ (aux_sym_9569 b ‖K.pt p‖)⁻¹ := le_trans aux_sym_6589 (by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith [aux_sym_9616 (K.pt p)]) (by linarith), one_mul]; exact aux_sym_9616 _)
    exact ⟨(g2 v d).1, (g2 v d).2, norm_le_of_mem_closedBall (d.trans (inv_le_one_of_one_le₀ (by linarith))) |>.trans (by linarith)⟩
  let s : AuxStruct23 K.N := ⟨𝓗, K.Ω, {v ∈ K.Ω | aux_sym_106 K (k + 1) θ J (K.pt v) ≠ 0}, 1, fun v => aux_sym_4166 K (k + 1) θ J b (K.pt v) ^ (b + 1), b + 1,
    K.op.1, aux_sym_5420, h2, ⟨one_mem _, fun _ _ => one_ne_zero⟩, by omega, fun p z => ⟨by
      push_cast; linarith [aux_sym_9616 (K.pt p), (aux_sym_9368 (K.pt p)).2], fun v aux_sym_6589 => (aux_sym_3452 p z.1 v aux_sym_6589).1⟩⟩
  have T : ∀ i, aux_sym_995 s 3 1 fun v => θ (K.pt v) i := fun i => .aux_decl_157 (mem _ (aux_sym_4243 i)) fun p z v aux_sym_6589 => by
    obtain ⟨a1, a2, -⟩ := aux_sym_3452 p z.1 v aux_sym_6589
    obtain ⟨c1, c2, -⟩ := x1 (K.pt p)
    have := norm_le_insert' (K.pt v) (K.pt p)
    refine (norm_le_pi_norm _ i).trans ((nu _ (K.bij.1 v a1).1).1.trans ((pow_le_pow_left₀ (by positivity)
      (show _ ≤ aux_sym_4166 K (k + 1) θ J b (K.pt p) ^ 2 by nlinarith) b).trans ?_))
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul _ (b + 1) 2)
  have co : ∀ q, aux_sym_995 s 3 0 (· q) := fun q => .aux_decl_157 (h3 q) fun p z v aux_sym_6589 => by
    rw [pow_zero, pow_one]
    exact (norm_le_pi_norm _ q).trans ((aux_sym_3452 p z.1 v aux_sym_6589).2.2.trans (by exact_mod_cast (s.aux_sym_3452 p z).1))
  have aux_sym_6602 : ∀ v ∈ K.Ω, aux_sym_7879 K θ J (K.pt v) = (of fun i => Fin.cons (θ (K.pt v) (J i)) fun p =>
      fderiv ℂ (fun w => θ (K.pt w) (J i)) v (Pi.single p 1) : Matrix (Fin (K.N + 1)) (Fin (K.N + 1)) ℂ).det := fun v aux_sym_6589 => by
    rw [aux_sym_7879, aux_sym_2902.aux_decl_357, (K.bij.1 v aux_sym_6589).2]
  have W : aux_sym_995 s 1 (b + 5) fun v => aux_sym_7879 K θ J (K.pt v) := ((aux_sym_3590.det (m := 2) (e := 2) (fun i => Fin.cases ((T (J i)).mono (by omega)
    one_le_two) fun p => (T (J i)).aux_sym_1508 p) (by omega) ((Fintype.card_fin _).trans_le (Nat.succ_le_succ N))).congr aux_sym_6602).mono one_le_two
      (by show 2 + (b + 1) + 2 ≤ _; omega)
  have T1 := fun i => (T i).mono (m' := 1) (e' := 3 * b) (by omega) (by omega)
  have a : aux_sym_995 s 1 (3 * b) fun v => aux_sym_106 K (k + 1) θ J (K.pt v) :=
    (((T (J 0)).mono (by omega) le_rfl).mul (W.pow (k + 1))).mono le_rfl (by omega)
  have hF : (fun v => aux_sym_106 K (k + 1) θ J (K.pt v)) ∈ 𝓗 := mul_mem (mem _ (aux_sym_4243 (J 0))) (pow_mem (mem _ aux_sym_10673) (k + 1))
  have lo : ∀ p ∈ s.Z, 1 ≤ s.X p ^ 2 ^ (3 * b) * ‖aux_sym_106 K (k + 1) θ J (K.pt p)‖ := fun p z => by
    have X := aux_sym_5471 z
    have n0 := left_ne_zero_of_mul z.2
    have n1 := right_ne_zero_of_mul z.2
    obtain ⟨c1, -, aux_sym_10146⟩ := x1 (K.pt p)
    obtain ⟨d1, d2⟩ := aux_sym_9368 (K.pt p)
    have t : ‖θ (K.pt p)‖ ≤ aux_sym_4166 K (k + 1) θ J b (K.pt p) * ‖θ (K.pt p) (J 0)‖ := (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith)
      (norm_nonneg _))).2 fun i => by
        rw [← div_le_iff₀ (norm_pos_iff.2 n0), ← norm_div]; exact (norm_le_pi_norm (aux_sym_6886 K (k + 1) θ J (K.pt p)) i.succ).trans aux_sym_10146
    have t1 : 1 ≤ s.X p * ‖θ (K.pt p) (J 0)‖ := (nu _ (K.bij.1 p z.1).1).2.trans ((mul_le_mul_of_nonneg_left t (by linarith)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right d1 (norm_nonneg _))))
    have w : ‖aux_sym_6886 K (k + 1) θ J (K.pt p) 0‖ ≤ s.X p := (norm_le_pi_norm _ 0).trans (aux_sym_10146.trans (le_trans (by nlinarith) d1))
    have e : θ (K.pt p) (J 0) ^ ((k + 1) * (K.N + 1) + 1 + 1) = aux_sym_6886 K (k + 1) θ J (K.pt p) 0 * aux_sym_106 K (k + 1) θ J (K.pt p) := by
      rw [aux_sym_6886, Fin.cons_zero, aux_sym_106, mul_left_comm, div_mul_cancel₀ _ n1, pow_succ']
    have u := one_le_pow₀ (n := (k + 1) * (K.N + 1) + 1 + 1) t1
    rw [mul_pow, ← norm_pow, e, norm_mul, ← mul_assoc] at u
    refine u.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left w (by positivity)).trans ?_) (norm_nonneg _))
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (aux_sym_8639 (by omega) aux_sym_1352 N).1
  have aux_sym_1183 := fun i => aux_lem_25991 hF a lo (mem _ (aux_sym_4243 i)) (T1 i)
  have aux_sym_10278 := aux_lem_25991 hF a lo (mem _ aux_sym_10673) (W.mono le_rfl (by omega))
  have aux_sym_6529 := aux_lem_25991 hF a lo (pow_mem (mem _ aux_sym_10673) (k + 1)) ((W.pow (k + 1)).mono le_rfl (by omega))
  have hi := aux_lem_27802 hF a lo
  have aux_sym_8253 : ∀ v ∈ (aux_decl_367 hF a lo).U, aux_sym_7879 K θ J (K.pt v) = θ (K.pt v) (J 0) ^ (K.N + 1) * (aux_sym_211 (aux_decl_268 K θ J) v).det := fun v aux_sym_6589 =>
    (aux_sym_6602 v aux_sym_6589.1).trans (aux_sym_298.det_lem_38 (aux_sym_5420 _ (mem _ (aux_sym_4243 (J 0))) v aux_sym_6589.1) (fun i => aux_sym_5420 _ (mem _ (aux_sym_4243 (J i.succ))) v aux_sym_6589.1)
      (left_ne_zero_of_mul aux_sym_6589.2) rfl fun _ => rfl)
  have nz : ∀ v ∈ (aux_decl_367 hF a lo).U, θ (K.pt v) (J 0) ≠ 0 ∧ aux_sym_7879 K θ J (K.pt v) ≠ 0 := fun v aux_sym_6589 =>
    ⟨left_ne_zero_of_mul aux_sym_6589.2, ne_zero_pow k.succ_ne_zero (right_ne_zero_of_mul aux_sym_6589.2)⟩
  refine ⟨aux_decl_367 hF a lo, rfl, h1, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun q => aux_lem_25991 hF a lo (h3 q) ((co q).mono (by omega) (by omega)),
    fun i => (((aux_sym_1183 (J i.succ)).mul aux_sym_6529).mul hi).congr fun v aux_sym_6589 => ?_, fun v aux_sym_6589 => right_ne_zero_of_mul (aux_sym_8253 v aux_sym_6589 ▸ (nz v aux_sym_6589).2),
    (((((aux_sym_1183 (J 0)).pow (K.N + 2)).mul (aux_sym_10278.pow k)).mul hi).mono le_rfl (by show _ ≤ 4 * (b + 1); omega)).congr fun v aux_sym_6589 => ?_⟩
  · obtain ⟨n0, n1⟩ := nz v aux_sym_6589
    simp only [aux_decl_268, aux_sym_106, Pi.pow_apply]; field_simp
  · obtain ⟨n0, n1⟩ := nz v aux_sym_6589
    have := aux_sym_8253 v aux_sym_6589
    refine inv_eq_of_mul_eq_one_right ?_
    simp only [aux_sym_106]; field_simp
    rw [pow_succ (aux_sym_7879 K θ J _), this]; ring

end aux_sym_4729.AuxNs475.AuxStruct153
