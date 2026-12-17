import Proofs.Matrix.MatrixTraceFinrank17
import Proofs.Matrix.MatrixDetSubmoduleEqZero4
import Proofs.Matrix.MatrixSubmoduleLinearMapEq68
import Proofs.Matrix.MatrixTraceSubmoduleEq14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_5268
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_10278.U aux_sym_6671.aux_sym_6529.aux_sym_7990 Submodule
open aux_sym_2962.AuxNs4467 (aux_sym_9224 aux_mem_lem_1004 aux_decl_445 aux_sym_3501)
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_11009 aux_sym_995)
open N.A (aux_sym_6353 AuxStruct67 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_1750)
open NormedSpace (exp)
open scoped N.aux_sym_10325
variable {n W : ℕ} {D : AuxStruct54} {x : aux_sym_3583 D.n ℝ} {T T' : ℝ}
theorem aux_decl_122 {R M N P : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N →ₗ[R] P) {s : Set M} {t : Set N} {V : Submodule R P} (h : ∀ a ∈ s, ∀ b ∈ t, f a b ∈ V) :
    ∀ a ∈ span R s, ∀ b ∈ span R t, f a b ∈ V := fun _ p b q =>
  (span_le (p := V.comap (f.flip b))).2 (fun a p => (span_le (p := V.comap (f a))).2 (h a p) q) p
def aux_sym_1028 (D : AuxStruct54) (R : Type) [CommRing R] : aux_sym_3583 D.n R →ₗ[R] aux_sym_3583 D.n R →ₗ[R] aux_sym_3583 D.n R := toLin'.toLinearMap ∘ₗ aux_sym_5248 D.L R
def aux_sym_9112 (D : AuxStruct54) (x : aux_sym_3583 D.n ℝ) (T : ℝ) : Set (aux_sym_3583 D.n ℝ) := {v | v ∈ aux_sym_1056 D.n ∧ 𝐐[D, x] v v ≤ T}
def AuxNs149 (n W : ℕ) (D : AuxStruct54) : Prop := D.n ≤ n ∧ auxDef_194 D ∧ |(aux_sym_9261 D.L ℤ).det| ≤ W ∧ 2 ≤ W
theorem aux_subset_lem_18 (l : T ≤ T') : aux_sym_9112 D x T ⊆ aux_sym_9112 D x T' := fun _ a => ⟨a.1, a.2.trans l⟩
theorem AuxNs149.mono (o : AuxNs149 n W D) {W' : ℕ} (l : W ≤ W') : AuxNs149 n W' D := ⟨o.1, o.2.1, o.2.2.1.trans (Nat.cast_le.2 l), o.2.2.2.trans l⟩
theorem AuxNs149.aux_sym_105 (o : AuxNs149 n W D) : (2 : ℝ) ≤ W := by exact_mod_cast o.2.2.2
theorem aux_decl_436 {a b : aux_sym_3583 D.n ℝ} (q : ⁅a, b⁆ = 0) : ⁅b, a⁆ = 0 := by rw [← lie_skew, q, neg_zero]
theorem aux_eq_lem_2690 {u v : aux_sym_3583 D.n ℝ} (e : ⁅x, v⁆ = 0) : 𝐐[D, x] u v = -aux_sym_4428 D u v := by
  rw [AuxStruct67.aux_sym_1750, (aux_lem_18148 D).aux_sym_5344, e, lie_zero, smul_zero, add_zero]
theorem aux_sym_8070 (l : D.n ≤ n) (t : 2 ≤ T) (m : x ∈ D.X) (h : x ∈ span ℝ (aux_sym_9112 D x T)) {Z : ℕ} (z : T ^ n ≤ Z) : AuxNs5263 D Z x :=
  ⟨m, fun a a0 => not_lt.1 fun s => by
  have C := aux_sym_1771 m
  have a1 : aux_sym_3459 a ≠ 0 := fun e => a0 (aux_injective_lem_97 (e.trans (map_zero (aux_sym_1027 _)).symm))
  have e0 := C.aux_lt_lem_13 a1
  replace s : T ^ n * 𝐐[D, x] (aux_sym_3459 a) (aux_sym_3459 a) < 1 := (mul_le_mul_of_nonneg_right z e0.le).trans_lt (aux_sym_1750 x _ _ ▸ s)
  let V := fun k : ℕ => span ℝ (aux_sym_9112 D x (T ^ k * 𝐐[D, x] (aux_sym_3459 a) (aux_sym_3459 a)))
  have aux_sym_1403 : Monotone V := fun i j l => span_mono (aux_subset_lem_18 (mul_le_mul_of_nonneg_right (aux_sym_5684 t l) e0.le))
  have a2 : aux_sym_3459 a ∈ V 0 := subset_span ⟨aux_mem_lem_517 a, by simp⟩
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ : ∃ k < n, V (k + 1) ≤ V k := by
    by_contra! c
    have : ∀ k ≤ n, k < Module.finrank ℝ (V k) := fun k l => by
      induction k with
      | zero => exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, a2⟩, fun e => a1 (congrArg Subtype.val e)⟩
      | succ k i => exact Nat.lt_of_le_of_lt (i (by omega)) (finrank_lt_finrank_of_lt (lt_of_le_not_ge (aux_sym_1403 k.le_succ) (c k l)))
    have := (this n le_rfl).trans_le (finrank_le _)
    rw [Module.finrank_fin_fun] at this
    omega
  have st : ∀ u ∈ V k, ⁅x, u⁆ ∈ V k := aux_decl_122 (aux_sym_1028 D ℝ) (fun b p u q => aux_sym_5555 (subset_span ⟨aux_mem_lem_810 p.1 q.1, (C.aux_decl_381 b u).trans (by
    rw [pow_succ', mul_assoc]; exact mul_le_mul p.2 q.2 (C.aux_sym_4426 _) (by linarith))⟩)) x h
  have aux_sym_5270 := aux_decl_122 (aux_sym_4428 D) (V := ⊥) (s := aux_sym_9112 D x (T ^ k * 𝐐[D, x] (aux_sym_3459 a) (aux_sym_3459 a))) (t := aux_sym_9112 D x (T ^ k * 𝐐[D, x] (aux_sym_3459 a) (aux_sym_3459 a))) fun u p v q => by_contra fun z => by
    have := (mul_le_mul_of_nonneg_right (aux_sym_5684 t aux_sym_5336.le) e0.le).trans_lt s
    exact ((aux_sym_10582 (aux_eq_lem_14256 p.1 q.1) z).trans (C.aux_sym_5119 u v)).not_gt (mul_lt_one_of_nonneg_of_lt_one_left (C.aux_sym_4426 _) (p.2.trans_lt this)
      (q.2.trans this.le))
  have a3 := aux_sym_1403 k.zero_le a2
  exact e0.ne' (neg_eq_zero.2 (aux_sym_5270 _ a3 _ ((aux_lem_18148 D).aux_sym_5344 x _ ▸ add_mem a3 (smul_mem _ _ (st _ (st _ a3))))))⟩
theorem aux_sym_8326 (l : D.n ≤ n) (t : 2 ≤ W) (m : x ∈ D.X) (h : ⊤ ≤ span ℝ (aux_sym_9112 D x W)) : |(aux_sym_9261 D.L ℤ).det| ≤ (W ^ (n * n + n) : ℕ) := by
  obtain ⟨s, s1, s2, aux_sym_7098⟩ := exists_linearIndependent ℝ (aux_sym_9112 D x W)
  let e := (Module.Basis.mk aux_sym_7098 (by rw [Subtype.range_coe, s2]; exact h)).indexEquiv (Pi.basisFun ℝ (Fin D.n))
  choose a p using fun i => (s1 (e.symm i).2).1
  have q : (of a).map (Int.cast : ℤ → ℝ) = of fun i => (e.symm i).1 := Matrix.ext fun i j => (Rat.cast_intCast _).symm.trans (congrFun (p i) j)
  have u := aux_sym_10582 ⟨_, (Int.cast_det (of a)).symm⟩ ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1
    (q ▸ aux_sym_7098.comp _ e.symm.injective))).ne_zero
  have b := det_le_lem_14 l (T := W) (by exact_mod_cast t) (A := (of a).map (Int.cast : ℤ → ℝ) * (aux_sym_9261 D.L ℝ * ((of a).map (Int.cast : ℤ → ℝ))ᵀ))
    fun i j => abs_le_of_sq_le_sq' (by
      rw [q, sq (W : ℝ)]
      exact ((aux_sym_1771 m).aux_sym_5119 _ _).trans (mul_le_mul (s1 (e.symm i).2).2 (s1 (e.symm j).2).2 ((aux_sym_1771 m).aux_sym_4426 _) W.cast_nonneg)) W.cast_nonneg |> abs_le.2
  rw [det_mul, det_mul, det_transpose, mul_left_comm, ← sq, abs_mul, ← aux_lem_13434, abs_sq] at b
  exact_mod_cast (show ((|(aux_sym_9261 D.L ℤ).det| : ℤ) : ℝ) ≤ _ from (Int.cast_abs.le.trans (le_mul_of_one_le_right (abs_nonneg _) u)).trans b)
theorem aux_sym_6682 (w : auxDef_4082) (n : ℕ) : ∃ c, ∀ D W x, AuxNs149 n W D → AuxNs5263 D W x → ∃ P, aux_sym_7659 D x P (W ^ (c + 1)) := by
  obtain ⟨c, w⟩ := aux_lt_lem_1142 w n
  refine ⟨3 * c, fun D W x o h => ((w D W o.1 o.2.1 o.2.2.1).2 W x h).imp fun P s => s.mono ?_⟩
  have := o.aux_sym_105
  exact (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_self_nonneg (W : ℝ)] : _ ≤ (W : ℝ) ^ 3) c).trans
    ((pow_mul _ _ _).ge.trans (aux_sym_5684 this (Nat.le_succ _)))
theorem aux_le_lem_6771 {P : aux_sym_5527 D.n} (s : aux_sym_7659 D x P T) : ⊤ ≤ span ℝ (aux_sym_9112 D x T) :=
  (aux_sym_490 P).span_eq.ge.trans (span_mono (Set.range_subset_iff.2 fun i => ⟨aux_mem_lem_1109 i, s.2.2 i⟩))
theorem aux_sym_4613 (t : (2 : ℝ) ≤ W) (c : ℕ) : (W : ℝ) ≤ (W ^ (c + 1)) ^ 1 := by rw [pow_one]; exact le_self_pow₀ (by linarith) c.succ_ne_zero
theorem aux_eq_zero_lem_1834 (w : auxDef_4082) (z : auxDef_961) (n : ℕ) : ∃ c, ∀ D W x (S : Set _), AuxNs149 n W D → x ∈ D.X → S ⊆ aux_sym_9112 D x W →
    (∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → x ∈ span ℝ S → aux_sym_5458 D (W ^ c) x := by
  obtain ⟨c, w⟩ := aux_sym_6682 w n
  obtain ⟨c1, aux_sym_7014⟩ := aux_decl_255 z n 1
  obtain ⟨c2, aux_sym_619⟩ := aux_decl_255 z n c1
  refine ⟨(n + 1) * ((c + 1) * c2 + 1), fun D W x S o m s k h => ?_⟩
  have C := aux_sym_1771 m
  have aux_sym_3055 := Nat.le_self_pow n.succ_ne_zero W
  have aux_sym_5344 : AuxNs5263 D (W ^ (n + 1)) x := aux_sym_8070 o.1 o.aux_sym_105 m (span_mono s h) (by exact_mod_cast aux_sym_5684 o.aux_sym_105 n.le_succ)
  replace o := o.mono aux_sym_3055
  replace s := s.trans (aux_subset_lem_18 (Nat.cast_le.2 aux_sym_3055))
  rw [pow_mul]
  generalize W ^ (n + 1) = W at o s aux_sym_5344
  obtain ⟨P, B⟩ := w D W x o aux_sym_5344
  have t := B.2.1
  obtain ⟨u, aux_sym_5336⟩ := aux_sym_7014 D x P _ S (fun a => N.A.ad a.1) o.1 B fun a i => ⟨aux_mem_lem_810 (s a.2).1 (aux_mem_lem_1109 i), (C.aux_decl_381 _ _).trans
    (aux_lem_2302 t ((s a.2).2.trans (aux_sym_4613 o.aux_sym_105 c)) (B.aux_sym_62 i) (C.aux_sym_4426 _))⟩
  obtain ⟨v, aux_sym_5555⟩ := aux_sym_619 D x P _ _ (fun j => N.A.ad (u j)) o.1 B fun j i => ⟨aux_mem_lem_810 (aux_sym_5336.1 j).1 (aux_mem_lem_1109 i), (C.aux_decl_381 _ _).trans
    (aux_lem_2302 t (aux_sym_5336.1 j).2.1 (B.aux_sym_62 i) (C.aux_sym_4426 _))⟩
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℝ (aux_sym_3583 D.n ℝ), ∀ a, a ∈ V ↔ ∀ j, N.A.ad (u j) a = 0 :=
    ⟨⨅ j, LinearMap.ker (N.A.ad (u j)), fun u => by simp only [mem_iInf, LinearMap.mem_ker]⟩
  have a0 : ∀ {a : aux_sym_3583 D.n ℝ} {s : Set (aux_sym_3583 D.n ℝ)}, (∀ b ∈ s, ⁅b, a⁆ = 0) → ∀ b ∈ span ℝ s, ⁅a, b⁆ = 0 := fun {a _} q =>
    (span_le (p := LinearMap.ker (N.A.ad a))).2 fun b r => aux_decl_436 (q b r)
  have a1 : ∀ a ∈ V, ∀ b : aux_sym_3583 D.n ℝ, (∀ s ∈ S, ⁅s, b⁆ = 0) → ⁅a, b⁆ = 0 := fun a p b q =>
    a0 (Set.forall_mem_range.2 ((hV a).1 p)) b (aux_sym_5336.2.1 b fun s => q s s.2)
  have aux_sym_3354 : ∀ a ∈ V, ⁅x, a⁆ = 0 := fun a p => aux_decl_436 (a1 a p x fun s q => a0 (fun b r => k b r s q) x h)
  have a2 : ∀ a ∈ N.aux_sym_10325.aux_sym_6682 V, ∀ b ∈ N.aux_sym_10325.aux_sym_6682 V, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => funext fun i => Rat.cast_eq_zero.1
    (congrFun ((aux_eq_lem_7051 a b).symm.trans (a1 _ p _ fun s r => aux_decl_436 (a1 _ q s fun s' r' => k s' r' s r))) i)
  have a3 : D.aux_sym_7570 (N.aux_sym_10325.aux_sym_6682 V) x := ⟨m, fun a p b q => a2 a p b q ▸ zero_mem _, span_le.2 (Set.range_subset_iff.2 fun j => by
    obtain ⟨⟨a, r⟩, -, q⟩ := aux_sym_5555.1 j
    rw [← r] at q ⊢
    exact aux_sym_7515 ((hV _).2 q)) (aux_sym_5555.2.1 x fun j => a0 (fun b r => (aux_sym_5336.1 j).2.2 ⟨b, r⟩) x h)⟩
  obtain ⟨N, n0, n1, q⟩ := aux_sym_5555.2.2 fun a p b => C.aux_eq_zero_lem_1274 (by rw [aux_eq_lem_2690 (aux_sym_3354 a ((hV a).2 p)), b, neg_zero])
  refine ⟨aux_lem_18024 aux_sym_5344 (Nat.le_self_pow (Nat.succ_ne_zero _) _), ?_, N, by
    exact_mod_cast n1.trans ((pow_mul _ _ _).ge.trans (aux_sym_5684 o.aux_sym_105 (Nat.le_succ _))), _, a3, fun a p b q => a2 a p b q ▸ zero_mem _, n0,
    fun a => (q a).imp fun b r => ⟨(hV _).2 r.1, fun u p => ?_⟩⟩
  · rw [AuxStruct54.sd, AuxStruct54.aux_sym_5355, finrank_eq_zero.2 (le_bot_iff.1 fun u a => ?_)]
    have := aux_eq_lem_12914 m a.2
    rw [show ad D.L ℝ x *ᵥ u = 0 from aux_sym_3354 u (aux_lem_31391.2 (fun _ p => (sInf_le a3.2 : D.aux_decl_364 x ≤ _) p) a.1), mulVec_zero] at this
    exact neg_eq_zero.1 this.symm
  have := r.2 _ ((hV _).1 p)
  rw [show (N : ℝ) • aux_sym_3459 a - aux_sym_3459 b = aux_sym_8218 ((N : ℚ) • aux_sym_7755 a - aux_sym_7755 b) from funext fun i => by simp [aux_sym_8218, aux_sym_7755]] at this
  exact Rat.cast_eq_zero.1 ((aux_sym_122.aux_eq_lem_5730 _ _).symm.trans this)
theorem aux_le_lem_587 (m : x ∈ D.X) {u v : aux_sym_3583 D.n ℝ} (h : 𝐐[D, x] (u - v) v = 0) : 𝐐[D, x] v v ≤ 𝐐[D, x] u u := by
  have := (aux_sym_1771 m).aux_sym_4426 (u - v)
  simp only [map_sub, LinearMap.sub_apply, (aux_sym_1771 m).aux_eq_lem_11920 v u] at h this
  linarith
theorem aux_eq_zero_lem_1149 (w : auxDef_4082) (z : auxDef_961) (n : ℕ) : ∃ c, ∀ D W x l, AuxNs149 n W D → aux_sym_5458 D W x → D.AuxNs199 D l → matrixDef_334 W l → aux_sym_816 l x = x →
    ∃ S ⊆ aux_sym_9112 D x (W ^ c), (∀ a ∈ S, aux_sym_816 l a = a ∧ ∀ b ∈ S, ⁅a, b⁆ = 0) ∧ x ∈ span ℝ S := by
  obtain ⟨c, w⟩ := aux_sym_6682 w n
  obtain ⟨c1, aux_sym_7014⟩ := aux_decl_255 z n 3
  obtain ⟨c2, aux_sym_619⟩ := aux_decl_255 z n (c1 + 4)
  refine ⟨(c + 1) * c2, fun D W x l o ⟨aux_sym_5344, s0, N, n1, U, u1, aux_sym_8753, n0, aux_sym_10939⟩ i ⟨q, q0, aux_sym_1323, aux_sym_9054⟩ e => ?_⟩
  obtain ⟨P, B⟩ := w D W x o aux_sym_5344
  have t := B.2.1
  have C := aux_sym_1771 aux_sym_5344.1
  have aux_sym_3354 : ∀ a ∈ aux_sym_4713 U, ⁅x, a⁆ = 0 := fun a p => (finrank_eq_zero.1 ((finrank_eq_lem_40 (aux_lem_4423 (aux_lem_32166 aux_sym_5344.1))).trans (congrArg (2 * ·) s0))).le
    ⟨mem_of_submodule_lem_51 (fun a p b q => aux_sym_7515 (aux_sym_8753 a p b q)) x u1.2.2 a p, a, rfl⟩
  choose b aux_sym_8407 aux_sym_6691 using fun i => aux_sym_10939 (P.1ᵀ i)
  replace aux_sym_6691 : ∀ i, ∀ a ∈ aux_sym_4713 U, aux_sym_4428 D ((N : ℝ) • aux_sym_490 P i - aux_sym_3459 (b i)) a = 0 := fun i a p => by
    rw [aux_eq_lem_478, show (N : ℝ) • aux_sym_3459 _ - aux_sym_3459 (b i) = aux_sym_8218 ((N : ℚ) • aux_sym_7755 (P.1ᵀ i) - aux_sym_7755 (b i)) from funext fun i => by simp [aux_sym_8218, aux_sym_7755]]
    exact aux_eq_zero_lem_1400 (aux_sym_6691 i) a p
  have aux_sym_5404 : ∀ i j, ⁅aux_sym_3459 (b i), aux_sym_490 P j⁆ ∈ aux_sym_1056 D.n ∧ 𝐐[D, x] ⁅aux_sym_3459 (b i), aux_sym_490 P j⁆ ⁅aux_sym_3459 (b i), aux_sym_490 P j⁆ ≤ (W ^ (c + 1)) ^ (3 + 1) := fun i j =>
    ⟨aux_mem_lem_810 (aux_mem_lem_517 _) (aux_mem_lem_1109 j), (C.aux_decl_381 _ _).trans (aux_lem_2302 t ((aux_le_lem_587 aux_sym_5344.1 ((aux_eq_lem_2690 (aux_sym_3354 _ (aux_sym_7515 (aux_sym_8407 i)))).trans (neg_eq_zero.2
      (aux_sym_6691 i _ (aux_sym_7515 (aux_sym_8407 i)))))).trans ((aux_eq_lem_14344 _ _).trans_le (aux_lem_2302 t (aux_le_lem_10494 t N.cast_nonneg ((Nat.cast_le.2 n1).trans (aux_sym_4613 o.aux_sym_105 c)))
      (B.aux_sym_62 i) (C.aux_sym_4426 _)))) (B.aux_sym_62 j) (C.aux_sym_4426 _))⟩
  have hx : (N : ℝ) • x = ∑ i, (aux_sym_490 P).repr x i • aux_sym_3459 (b i) := sub_eq_zero.1 (aux_eq_zero_lem_1310 (aux_lem_4423 u1) _ (sub_mem (smul_mem _ _ u1.2.2)
    (sum_mem fun i _ => smul_mem _ _ (aux_sym_7515 (aux_sym_8407 i)))) fun a p => by
      nth_rw 1 [← (aux_sym_490 P).sum_repr x]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct]; exact smul_eq_zero_of_right _ (aux_sym_6691 i a p))
  obtain ⟨u, aux_sym_5336⟩ := aux_sym_7014 D x P _ _ (fun i => aux_sym_6671.N.A.ad (aux_sym_3459 (b i))) o.1 B aux_sym_5404
  obtain ⟨v, v1, v2, -⟩ := aux_sym_619 D x P _ _ (fun j : Option (Fin D.n ⊕ Fin D.n) => j.elim ((q : ℝ) • ((aux_sym_1372 l).mulVecLin - LinearMap.id))
    fun j => aux_sym_6671.N.A.ad (j.elim u fun i => aux_sym_3459 (b i))) o.1 B (by
    rintro (_ | j | j) k
    · show (q : ℝ) • (aux_sym_1372 l *ᵥ aux_sym_490 P k - aux_sym_490 P k) ∈ _ ∧ 𝐐[D, x] ((q : ℝ) • (aux_sym_1372 l *ᵥ aux_sym_490 P k - aux_sym_490 P k)) ((q : ℝ) • _) ≤ _
      have := aux_eq_lem_3448 (aux_lem_29334 i).1 x (aux_sym_490 P k) (aux_sym_490 P k)
      have a := aux_lem_18243 t (B.aux_sym_62 k) (B.aux_sym_62 k)
      rw [show aux_sym_1372 l *ᵥ x = x from e] at this
      exact ⟨smul_sub (q : ℝ) _ (aux_sym_490 P k) ▸ sub_mem (aux_mem_lem_1768 aux_sym_9054 (aux_mem_lem_1109 k)) (aux_mem_lem_1897 ⟨q, rfl⟩ (aux_mem_lem_1109 k)), (aux_eq_lem_14344 _ _).trans_le
        ((aux_lem_2302 t (aux_le_lem_10494 t q.cast_nonneg ((Nat.cast_le.2 aux_sym_1323).trans (aux_sym_4613 o.aux_sym_105 c))) ((C.aux_lem_975 _ _).trans
          (by linarith [aux_lem_18243 t a a] : _ ≤ ((W : ℝ) ^ (c + 1)) ^ (1 + 1 + 1))) (C.aux_sym_4426 _)).trans (aux_sym_5684 t (by omega)))⟩
    exacts [⟨aux_mem_lem_810 (aux_sym_5336.1 j).1 (aux_mem_lem_1109 k), ((C.aux_decl_381 _ _).trans (aux_lem_2302 t (aux_sym_5336.1 j).2.1 (B.aux_sym_62 k) (C.aux_sym_4426 _))).trans (aux_sym_5684 t (by omega))⟩,
      ⟨(aux_sym_5404 j k).1, (aux_sym_5404 j k).2.trans (aux_sym_5684 t (by omega))⟩])
  refine ⟨_, Set.range_subset_iff.2 fun j => ⟨(v1 j).1, pow_mul (W : ℝ) _ _ ▸ (v1 j).2.1⟩, Set.forall_mem_range.2 fun j => ⟨sub_eq_zero.1
    ((smul_eq_zero_iff_right (Nat.cast_ne_zero.2 q0.ne' : (q : ℝ) ≠ 0)).1 ((v1 j).2.2 none)), Set.forall_mem_range.2 fun k =>
    (span_le (p := LinearMap.ker (aux_sym_6671.N.A.ad (v j)))).2 (Set.range_subset_iff.2 fun i => aux_decl_436 ((v1 j).2.2 (some (.inl i))))
      (aux_sym_5336.2.1 _ fun i => (v1 k).2.2 (some (.inr i)))⟩, v2 x ?_⟩
  rintro (_ | j | j)
  · exact smul_eq_zero_of_right (q : ℝ) (sub_eq_zero.2 e)
  · refine (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 n0.ne' : (N : ℝ) ≠ 0)).1 ((lie_smul _ (u j) x).symm.trans ?_)
    rw [hx, lie_sum]
    exact Finset.sum_eq_zero fun i _ => (lie_smul _ _ _).trans (smul_eq_zero_of_right _ (aux_decl_436 ((aux_sym_5336.1 j).2.2 i)))
  exact aux_decl_436 (aux_sym_3354 _ (aux_sym_7515 (aux_sym_8407 j)))

end aux_sym_6671.aux_sym_6529.aux_sym_5268
