import Proofs.Matrix.MatrixDetFinrankMem3
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinearMapLe16
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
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
theorem aux_exists_lem_517 (w : AuxNs2779) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 10) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun c => ∀ D W x, AuxNs149 n W D → AuxNs5263 D W x → ∃ P, aux_sym_7659 D x P (W ^ (c + 1)) := by
  obtain ⟨c, w⟩ := aux_lt_lem_763 w n
  refine ⟨3 * c, fun D W x o h => ((w D W o.1 o.2.1 o.2.2.1).2 W x h).imp fun P s => s.mono ?_⟩
  have := o.aux_sym_105
  exact (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_self_nonneg (W : ℝ)] : _ ≤ (W : ℝ) ^ 3) c).trans
    ((pow_mul _ _ _).ge.trans (aux_sym_5684 this (Nat.le_succ _)))
theorem aux_eq_zero_lem_1862 (w : AuxNs2779) (z : AuxNs600) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 11) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun c => ∀ D W x (S : Set _), AuxNs149 n W D → x ∈ D.X → S ⊆ aux_sym_9112 D x W →
    (∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → x ∈ span ℝ S → aux_sym_5458 D (W ^ c) x := by
  obtain ⟨c, w⟩ := aux_exists_lem_517 w n
  obtain ⟨c1, aux_sym_7014⟩ := linear_map_le_lem_3 z n 1
  obtain ⟨c2, aux_sym_619⟩ := linear_map_le_lem_3 z n c1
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
theorem aux_eq_zero_lem_1970 (w : AuxNs2779) (z : AuxNs600) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 11) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun c => ∀ D W x l, AuxNs149 n W D → aux_sym_5458 D W x → D.AuxNs199 D l → matrixDef_334 W l → aux_sym_816 l x = x →
    ∃ S ⊆ aux_sym_9112 D x (W ^ c), (∀ a ∈ S, aux_sym_816 l a = a ∧ ∀ b ∈ S, ⁅a, b⁆ = 0) ∧ x ∈ span ℝ S := by
  obtain ⟨c, w⟩ := aux_exists_lem_517 w n
  obtain ⟨c1, aux_sym_7014⟩ := linear_map_le_lem_3 z n 3
  obtain ⟨c2, aux_sym_619⟩ := linear_map_le_lem_3 z n (c1 + 4)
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
