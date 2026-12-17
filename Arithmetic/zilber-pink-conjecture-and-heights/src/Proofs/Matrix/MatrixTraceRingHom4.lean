import Proofs.Polynomial.PolyMatrixSubmoduleEqZero3
import Proofs.Polynomial.PolyMatrixTraceDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_6501
open Matrix Module aux_sym_6671.L aux_sym_6671.AuxStruct54
open aux_sym_9078 (aux_sym_5591)

section
variable {n : ℕ} {N : ℕ} {A B : aux_sym_5046 n ℤ}
def aux_sym_3555 (N : ℕ) : aux_sym_5046 n ℤ →+* aux_sym_5046 n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem aux_iff_lem_1224 : aux_sym_2711 N A B ↔ aux_sym_3555 N A = aux_sym_3555 N B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm
theorem aux_lem_98 {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h _ (Nat.succ_pos a.natAbs)) (Nat.lt_succ_self _)
theorem aux_sym_5763 (h : ∀ N, 0 < N → aux_sym_2711 N A B) : A = B :=
  sub_eq_zero.1 (Matrix.ext fun i j => aux_lem_98 fun N a => h N a i j)
theorem trace_eq_lem_50 (A : aux_sym_5046 n ℤ) : (aux_sym_3555 N A).trace = (A.trace : ℤ) := by simp [aux_sym_3555, trace]

theorem aux_lem_13115 {Q T : aux_sym_5046 n ℝ} (h : Q.PosDef) (s : Tᵀ * Q = Q * T) (z : T ≠ 0) : 0 < (T * T).trace := by
  obtain ⟨P, P', d, e, -, rfl⟩ := aux_lem_15494 h s
  rw [mul_assoc, ← mul_assoc P', ← mul_assoc P', mul_eq_one_comm.1 e, one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, mul_eq_one_comm.1 e, one_mul, diagonal_mul_diagonal, trace_diagonal]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (show d ≠ 0 by rintro rfl; exact z (by simp))
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
end

variable {D : AuxStruct54} {u u' : ℕ → aux_sym_5046 D.n ℤ} {y : aux_sym_3583 D.n ℝ}

theorem aux_lem_7641 (w : aux_sym_7879 D u u') {A B : aux_sym_5046 D.n ℤ} (h : ∀ N, 0 < N → aux_sym_3555 N A * aux_sym_3555 N (u N) = aux_sym_3555 N B * aux_sym_3555 N (u N)) : A = B :=
  aux_sym_5763 fun N a => aux_iff_lem_1224.2 (by
    have e := aux_iff_lem_1224.1 (w.inv N a).2
    rw [map_mul, map_one] at e
    rw [← mul_one (aux_sym_3555 N A), ← e, ← mul_assoc, h N a, mul_assoc, e, mul_one])

theorem aux_sym_35 (aux_sym_2616 : aux_sym_10335) (w : aux_sym_7879 D u u') (aux_sym_10939 : aux_sym_2711 3 (u 3) 1) {Q : aux_sym_5046 D.n ℝ} (hQ : Q.PosDef) (S : Set (aux_sym_5046 D.n ℤ))
    (h : ∀ z ∈ S, (z.map Int.cast)ᵀ * Q = Q * z.map Int.cast ∧ ∃ z' ∈ S, ∀ M, 0 < M → aux_sym_2711 M (u M * z) (z' * u M)) :
    ∀ z ∈ S, ∀ M, 0 < M → aux_sym_2711 M (u M * z) (z * u M) := by
  let c : aux_sym_5046 D.n ℤ →+* aux_sym_5046 D.n ℝ := (Int.castRingHom ℝ).mapMatrix
  let A : AddSubgroup (ℕ → aux_sym_5046 D.n ℤ) :=
    { carrier := {z | ∀ j, (c (z j))ᵀ * Q = Q * c (z j) ∧
        ∀ M, 0 < M → aux_sym_3555 M (u M) * aux_sym_3555 M (z j) = aux_sym_3555 M (z (j + 1)) * aux_sym_3555 M (u M)}
      add_mem' := fun a b j => ⟨by rw [Pi.add_apply, map_add, transpose_add, add_mul, mul_add, (a j).1, (b j).1],
        fun M m => by rw [Pi.add_apply, Pi.add_apply, map_add, map_add, add_mul, mul_add, (a j).2 M m, (b j).2 M m]⟩
      zero_mem' := fun j => ⟨by simp, fun M m => by simp⟩
      neg_mem' := fun a j => ⟨by rw [Pi.neg_apply, map_neg, transpose_neg, neg_mul, mul_neg, (a j).1],
        fun M m => by rw [Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, neg_mul, mul_neg, (a j).2 M m]⟩ }
  have key := aux_sym_2616 A (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => (a.1 0 * b.1 0).trace) fun b b' => by
      rw [← trace_add, ← mul_add]; rfl) fun a a' => AddMonoidHom.ext fun b =>
        show ((a.1 0 + a'.1 0) * b.1 0).trace = _ + _ by rw [add_mul, trace_add]; rfl)
    (fun a => ⟨fun j => a.1 (j + 1), fun j => a.2 (j + 1)⟩) (fun a b => trace_mul_comm (a.1 0) (b.1 0)) (fun a ne => by
      have z : c (a.1 0) ≠ 0 := fun e => ne (Subtype.ext (funext fun j => by
        induction j with
        | zero => exact Matrix.ext fun p q => Int.cast_eq_zero.1 (congrFun (congrFun e p) q)
        | succ j ih =>
          refine aux_lem_7641 w fun M m => ?_
          rw [← (a.2 j).2 M m, show a.1 j = 0 from ih]
          simp))
      have := aux_lem_13115 hQ (a.2 0).1 z
      rw [← map_mul, show (c (a.1 0 * a.1 0)).trace = ((a.1 0 * a.1 0).trace : ℤ) by simp [c, trace, mul_apply]] at this
      exact_mod_cast this) (fun a b => sub_eq_zero.1 (aux_lem_98 fun M m => by
      have e := aux_iff_lem_1224.1 (w.inv M m).2
      rw [map_mul, map_one] at e
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 ?_
      change (((a.1 1 * b.1 1).trace - (a.1 0 * b.1 0).trace : ℤ) : ZMod M) = 0
      rw [Int.cast_sub, ← trace_eq_lem_50, ← trace_eq_lem_50, map_mul, map_mul, ← mul_one (aux_sym_3555 M (b.1 1)), ← e, ← mul_assoc (aux_sym_3555 M (b.1 1)),
        ← (b.2 0).2 M m, ← mul_assoc, ← mul_assoc, ← (a.2 0).2 M m, trace_mul_comm, ← mul_assoc, ← mul_assoc,
        mul_eq_one_comm.1 e, one_mul, sub_self])) (fun a => by
      have e : ∀ j, aux_sym_2711 3 (a.1 (j + 1)) (a.1 j) := fun j => aux_iff_lem_1224.2 (by
        have := (a.2 j).2 3 three_pos
        rw [aux_iff_lem_1224.1 aux_sym_10939, map_one, one_mul, mul_one] at this
        exact this.symm)
      choose b hb using e
      obtain ⟨b, hb⟩ : ∃ b : ℕ → aux_sym_5046 D.n ℤ, ∀ j, a.1 (j + 1) - a.1 j = 3 • b j :=
        ⟨fun j => Matrix.of (b j), fun j => Matrix.ext fun p q => (hb j p q).trans (nsmul_eq_mul 3 _).symm⟩
      refine ⟨⟨b, fun j => ⟨?_, fun M m => ?_⟩⟩, Subtype.ext (funext hb)⟩
      · have hc : (3 : ℝ) • c (b j) = c (a.1 (j + 1)) - c (a.1 j) := by
          rw [← map_sub, hb, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
        refine smul_right_injective _ (three_ne_zero (α := ℝ)) (show (3 : ℝ) • (_ * Q) = (3 : ℝ) • (Q * _) from ?_)
        rw [← smul_mul_assoc, ← transpose_smul, ← mul_smul_comm, hc, transpose_sub, sub_mul, mul_sub, (a.2 j).1, (a.2 (j + 1)).1]
      · have aux_sym_9946 := Nat.mul_pos three_pos m
        have e : aux_sym_2711 (3 * M) (u (3 * M) * 3 • b j) (3 • b (j + 1) * u (3 * M)) := aux_iff_lem_1224.2 (by
          rw [← hb, ← hb, map_mul, map_mul, map_sub, map_sub, mul_sub, sub_mul, (a.2 j).2 _ aux_sym_9946, (a.2 (j + 1)).2 _ aux_sym_9946])
        rw [aux_iff_lem_1224.1 (w.aux_sym_6375 M _ aux_sym_9946 (Dvd.intro_left 3 rfl)).1, ← map_mul, ← map_mul]
        refine aux_iff_lem_1224.1 fun p q => (mul_dvd_mul_iff_left (three_ne_zero (α := ℤ))).1 ?_
        have := e p q
        rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul, Matrix.smul_apply, nsmul_eq_mul] at this)
  choose! f f1 f2 using fun z a => (h z a).2
  intro z hz M m
  have s : ∀ j, f^[j] z ∈ S := fun j => Function.Iterate.rec (· ∈ S) hz f1 j
  have := congrFun (congrArg Subtype.val (key ⟨fun j => f^[j] z, fun j => ⟨(h _ (s j)).1, fun M m => by
    simp only [← map_mul, Function.iterate_succ_apply']
    exact aux_iff_lem_1224.1 (f2 _ (s j) M m)⟩⟩)) 0
  have e := f2 z hz M m
  rwa [show f z = z from this] at e

theorem aux_eq_lem_6933 {U : aux_sym_5898 D.n} {N : ℕ} {v : aux_sym_5046 D.n ℤ} (h : D.aux_sym_5787 U y) (p : D.AuxNs244 U N v) :
    (v.map Int.cast)ᵀ * D.aux_sym_6532 y = D.aux_sym_6532 y * v.map Int.cast := by
  have e : ((N : ℝ) • 1 - v.map Int.cast)ᵀ * D.aux_sym_6532 y * v.map Int.cast = 0 := Matrix.ext fun i j => by
    have a := aux_eq_zero_lem_549 (p.2 (Pi.single i 1)).2 (aux_sym_122.aux_mem_lem_1262 h (aux_sym_7515 (p.2 (Pi.single j 1)).1))
    rw [aux_decl_12, ← neg_eq_zero, ← aux_sym_122.aux_lem_31129] at a
    rw [mul_assoc, Matrix.zero_apply, ← a, mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · simp [aux_sym_8218, aux_sym_7755, one_apply, Pi.single_apply, apply_ite]
    · simp [aux_sym_8218, aux_sym_7755, mul_apply, mulVec, dotProduct, Pi.single_apply]
  have s : (D.aux_sym_6532 y)ᵀ = D.aux_sym_6532 y := (aux_sym_122.aux_lem_24295 h.1).isHermitian
  have e' := congrArg transpose e
  rw [transpose_mul, transpose_mul, transpose_transpose, s, transpose_zero, mul_sub, mul_sub, sub_eq_zero] at e'
  rw [transpose_sub, sub_mul, sub_mul, sub_eq_zero, mul_assoc _ᵀ, mul_assoc _ᵀ, ← e'] at e
  refine smul_right_injective _ (Nat.cast_ne_zero.2 p.1.ne' : (N : ℝ) ≠ 0) ?_
  simpa using e.symm

theorem of_ring_hom_complex_lem_28 (aux_sym_2616 : aux_sym_10335) (aux_sym_10256 : F.aux_sym_3740) (m0 : aux_sym_67) (k : K) (aux_sym_1771 : aux_sym_9258) {C : AuxNs3698 D} (c1 : AuxNs1361 C) {σ : ℂ ≃+* ℂ} {U : aux_sym_5898 D.n}
    (m : C.AuxNs1714 σ y y u) (aux_sym_1530 : D.AuxNs458 U y) : AuxNs339 u U U := by
  obtain ⟨u', w, -⟩ := (m0 D C σ y y u m).1
  have st : ∀ N U v, D.AuxNs458 U y → D.AuxNs244 U N v → ∃ U' v', D.AuxNs458 U' y ∧ D.AuxNs244 U' N v' ∧ AuxNs339 u U U' ∧
      ∀ M, 0 < M → aux_sym_2711 M (u M * v) (v' * u M) := fun N U v t p => by
    obtain ⟨U', t', a1, a2, -⟩ := aux_sym_1771 D C σ y y u U c1 m t
    obtain ⟨N', d⟩ := (aux_sym_10256 D U' y t'.1).1
    obtain ⟨v', aux_sym_8407, aux_sym_6691⟩ := ((k D u u' w U U' a1).2.2.2.2 a2.le).2 N v N' p d
    exact ⟨U', v', t', aux_sym_8407, a1, aux_sym_6691⟩
  obtain ⟨N, d⟩ := (aux_sym_10256 D U y aux_sym_1530.1).1
  obtain ⟨v, p⟩ := ((aux_sym_10256 D U y aux_sym_1530.1).2.1 N).1 d
  have fx := aux_sym_35 aux_sym_2616 w (C.wf _ _ _ _ m).2.2.1 (aux_sym_122.aux_lem_24295 aux_sym_1530.1.1) {v | ∃ U, D.AuxNs458 U y ∧ D.AuxNs244 U N v}
    (fun v ⟨U, t, p⟩ => ⟨aux_eq_lem_6933 t.1 p, (st N U v t p).elim fun U' ⟨v', a⟩ => ⟨v', ⟨U', a.1, a.2.1⟩, a.2.2.2⟩⟩) v ⟨U, aux_sym_1530, p⟩
  obtain ⟨U', v', t', p', a1, a2⟩ := st N U v aux_sym_1530 p
  obtain rfl : v = v' := aux_lem_7641 w fun M a => by
    rw [← map_mul, ← map_mul, ← aux_iff_lem_1224.1 (fx M a), aux_iff_lem_1224.1 (a2 M a)]
  refine fun M a x hx => (a1 M a x hx).imp fun b hb => ⟨?_, hb.2⟩
  have e := aux_sym_122.aux_sym_5360 t'.1 (sub_mem (U'.smul_mem (N : ℚ) hb.1) (p'.2 b).1) (p'.2 b).2
  rw [← U.smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne' : (N : ℚ) ≠ 0), sub_eq_zero.1 e]
  exact (p.2 b).1

theorem aux_sym_8975 (aux_sym_2616 : aux_sym_10335) (aux_sym_10256 : F.aux_sym_3740) (m0 : aux_sym_67) (k : K) (c1 : AuxNs335) (aux_sym_1771 : aux_sym_9258) : auxDef_10222 :=
  fun D C _ _ _ _ m aux_sym_1530 => of_ring_hom_complex_lem_28 aux_sym_2616 aux_sym_10256 m0 k aux_sym_1771 (c1 D C) m aux_sym_1530

end aux_sym_6671.aux_sym_2902.aux_sym_6501
