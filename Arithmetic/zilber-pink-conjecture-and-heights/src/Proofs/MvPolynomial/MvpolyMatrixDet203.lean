import Proofs.MvPolynomial.MvpolyMatrixComplexLe18
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe11

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace aux_sym_4729.aux_sym_6445.AuxNs2714
open aux_sym_6671 aux_sym_4729.K Matrix MvPolynomial
open aux_sym_10278.J (aux_lem_6526 aux_sym_5190)
variable {D : AuxStruct54} {κ : Type} [Fintype κ] {F : ℕ → ℕ} {M w r j k R B Z : ℕ} (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_10261 : auxDef_369) (it : AuxStruct23.AuxNs2474) (ho : AuxStruct23.complexContinuousNormDef_2)
open aux_sym_2962.MvpolyMatrixNs20 (aux_sym_10111 aux_lem_12434 aux_eq_lem_411)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)
open AuxNs924 K.P

omit [Fintype κ] in
theorem aux_sym_4819 {x : κ → ℂ} {c : ℂ} (h : aux_sym_1633 Z x) (n : c ≠ 0) : aux_sym_1633 Z fun i => c * x i :=
  let ⟨s, a, b⟩ := h.2
  ⟨fun e => h.1 (funext fun i => (mul_eq_zero.1 (congrFun e i)).resolve_left n), s * c⁻¹, mul_ne_zero a (inv_ne_zero n), fun i => by
    rw [mul_assoc, inv_mul_cancel_left₀ n]; exact b i⟩
theorem aux_sym_192 {G : Matrix (Fin r) (Fin r) ℝ} {y : Fin r → ℝ} (z : aux_sym_6058 Z) (l : r ≤ Z) (a : auxDef_6426 ℝ Z G) (b : auxDef_6426 ℝ Z y) :
    auxDef_6426 ℝ (A 1 Z) (G *ᵥ y) :=
  have : aux_sym_2733 (aux_sym_4813 z) r 0 := ⟨l⟩
  have : aux_sym_8737 ℝ (aux_sym_4813 z) G 0 := ⟨a⟩
  have : aux_sym_8737 ℝ (aux_sym_4813 z) y 0 := ⟨b⟩
  aux_lem_30636 (K.aux_sym_13 (aux_sym_4813 z) 99) (aux_le_lem_1210 z 99)
variable (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035)
include lv aux_sym_10256 aux_sym_6849 aux_sym_1033
theorem aux_lem_24160 {γ : aux_sym_5527 D.n} {y} (z : aux_sym_6058 Z) (n : D.n ≤ Z) (h : γ ∈ D.aux_sym_5807 M) (s : ∀ i j, |γ.1 i j| ≤ Z) (c : aux_sym_1951 D Z y) :
    aux_sym_1951 D (A 1 Z) (aux_sym_47 γ y) := by
  obtain ⟨-, -, a, b, -⟩ := aux_sym_6849 D D _ _ y ((lv D 3).2 γ (aux_lem_7335 h))
    (L.aux_lem_4423 (aux_sym_10256 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩).2.2.2.2.1)
  rw [show aux_sym_4062 (aux_sym_5088 γ) = L.aux_sym_7426 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at a b
  exact ⟨((aux_sym_1033 D).2.1 _ (AuxStruct23.aux_sym_9938 lv h c.1.1)).2 ((congrArg (D.aux_sym_5355 · _) b).trans (a.trans (((aux_sym_1033 D).2.1 y c.1.1).1 c.1))),
    aux_sym_192 z n (fun x => aux_lem_17504 (s x.1 x.2.1) (le_trans (by decide) z)) c.2⟩
include aux_sym_10261 it ho
theorem aux_sym_10528 (cn : aux_sym_10665.auxDef_10560) (aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3) (g : AuxStruct114 F) : auxDef_8036 F := fun D R q B b M w r η m l u v γ h => by
  have z : aux_sym_6058 B := le_trans q.sd.1 b
  have a1 := aux_sym_10656 g B
  have a2 := aux_sym_10656 g (F B)
  have a3 := aux_sym_10656 g (F (F B))
  have aux_sym_6438 := aux_sym_10656 g (F (F (F B)))
  have h_step_18541 : ∀ i, D.AuxStruct153 M w (η · i) := fun i => by
    have := (u.2.2 1 (η · i)).2 ⟨X i, isHomogeneous_X _ i, by simp⟩
    rwa [mul_one] at this
  have aux_sym_4912 : D.aux_sym_5807 M ≤ D.aux_sym_5807 3 := aux_sym_10111 m.2.1
  obtain ⟨δ, t1, t2, aux_sym_9222⟩ : ∃ δ ∈ D.aux_sym_5807 3, γ * δ⁻¹ ∈ D.aux_sym_5807 M ∧ ∀ i j, |δ.1 i j| ≤ F B :=
    let ⟨t, a, _, c⟩ := (q.gen B b M m).2 γ⁻¹ (aux_sym_10111 (one_dvd 3) (inv_mem h))
    ⟨t⁻¹, inv_mul_cancel_right t⁻¹ γ ▸ mul_mem (aux_sym_4912 c) h, inv_mem_iff.1 (by rwa [_root_.mul_inv_rev, inv_inv]), fun i j => (a i j).2⟩
  have aux_sym_2110 : ∀ β y, (fun i => aux_sym_10665.aux_sym_120 D β w (η · i) y) = fun i => (D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D β) y ^ w)⁻¹ * η (aux_sym_47 β y) i := fun β y =>
    funext fun i => div_eq_inv_mul _ _
  have : aux_sym_2733 (aux_sym_4813 z) w 0 := ⟨le_trans (by omega) l⟩
  have z' : 65536 ≤ B := z
  obtain ⟨τ, P, -, hP⟩ := aux_sym_6207 lv aux_sym_10261 it ho (Z := F (F (F (F B)))) (j := 1) (f := fun y i => aux_sym_10665.aux_sym_120 D γ w (η · i) y) m.1
    (le_trans z (by omega)) (by rw [Fintype.card_fin]; omega) u.2 
    (fun i => by rw [mul_one]; exact ((aux_sym_6198 D).2.2 _ _ _ (aux_lem_7335 h)).2.1 _ (h_step_18541 i))
    ⟨by simpa using u.2.1, fun j φ a => by
      rw [mul_one] at a
      obtain ⟨P, p1, p2⟩ := (u.2.2 j φ).1 ⟨a.1, fun β e => a.2 β (aux_sym_4912 e)⟩
      refine (hb p1).imp fun C c y e => le_of_eq_of_le (congrArg _ ?_) (c _)
      simp only [aux_sym_2110]
      rw [hom p1, ← p2 _ (AuxStruct23.aux_sym_9938 lv h e), ← aux_lem_12434 cn a h e, aux_sym_10665.aux_sym_120, inv_pow, ← pow_mul, div_eq_inv_mul]⟩
    (fun k e _ => aux_sym_4091 lv g q b m (e.trans (AuxNs76 g (aux_le_lem_3231 z _)))) fun y c => ⟨c.1.1, (v _ (by omega) y c).mono aux_sym_6438, by
      rw [← funext fun i => aux_eq_lem_411 cn (h_step_18541 i) t1 t2 c.1.1, aux_sym_2110]
      exact aux_sym_4819 (v _ (by omega) _ ((aux_lem_24160 lv aux_sym_10256 aux_sym_6849 aux_sym_1033 (le_trans z (by omega)) (q.sd.2.1.1.trans (by omega)) t1
        (fun i j => (aux_sym_9222 i j).trans (Nat.cast_le.2 a2)) c).mono (AuxNs76 g le_rfl)))
          (inv_ne_zero (pow_ne_zero _ (aux_sym_10665.P.aux_sym_8275 cn (aux_lem_7335 t1) c.1.1).1))⟩
  obtain ⟨N, n1, aux_sym_6544⟩ : ∃ N : Matrix (Fin r) (Fin r) ℂ, (∀ i a, aux_sym_1701 (A 4 (F (F (F (F B))))) (N i a)) ∧
      ∀ y ∈ D.X, ∀ i, aux_sym_10665.aux_sym_120 D γ w (η · i) y = ((τ • N) *ᵥ η y) i :=
    ⟨fun i a => (P i).coeff (.single a 1), fun i a => (hP i).2.1 _, fun y e i => ((hP i).2.2 y e).trans (by
      rw [aux_decl_292 (hP i).1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)⟩
  have aux_sym_9569 : ∀ n, ∀ y ∈ D.X, ∀ i, aux_sym_10665.aux_sym_120 D (γ ^ n) w (η · i) y = ((τ • N) ^ n *ᵥ η y) i := fun n => by
    induction n with
    | zero => exact fun y e i => by rw [pow_zero, pow_zero, one_mulVec]; exact aux_lem_12434 cn (h_step_18541 i) (one_mem _) e
    | succ n ih =>
      intro y e i
      rw [pow_succ, ← aux_sym_2962.K.aux_eq_lem_1253 cn _ h e, aux_sym_10665.aux_sym_120, ih _ (AuxStruct23.aux_sym_9938 lv h e), pow_succ, ← mulVec_mulVec, ← funext (aux_sym_6544 y e)]
      simp only [aux_sym_10665.aux_sym_120, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
  obtain ⟨n, n0, aux_sym_1545, nm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (aux_sym_5190 lv m.1).2.1.ne' h
  have dt := congrArg det (show (τ • N) ^ n = 1 from Matrix.ext fun i a => sub_eq_zero.1
    (Fintype.linearIndependent_iff.1 u.1 (((τ • N) ^ n - 1) i) (funext fun y => (Finset.sum_apply _ _ _).trans
      ((congrFun (sub_mulVec _ _ (η y)) i).trans (sub_eq_zero.2 ((aux_sym_9569 n y y.2 i).symm.trans
        ((aux_lem_12434 cn (h_step_18541 i) nm.1.1 y.2).trans (congrFun (one_mulVec _) i).symm))))) a))
  rw [det_pow, det_smul, det_one, Fintype.card_fin] at dt
  replace aux_sym_1545 := aux_sym_1545.trans ((aux_sym_5190 lv m.1).2.2.trans (aux_sym_9982 g (aux_sym_9924 q.sd b) m))
  have aux_sym_6135 := aux_sym_6445.aux_le_lem_2368 4 (F (F (F (F B))))
  have e : A 5 (A 4 (F (F (F (F B))))) ≤ F^[9] B := (aux_eq_lem_9196 _ _ _).trans_le ((g.le _).trans (aux_lem_14776 g (j := 5) (k := 9) (by omega) B))
  generalize A 4 _ = Y at n1 aux_sym_6135 e
  have y : aux_sym_6058 Y := le_trans z (by omega)
  refine ⟨τ • N, fun i a => ?_, aux_sym_6544⟩
  have : aux_sym_2733 (aux_sym_4813 y) r 0 := ⟨show r ≤ Y by omega⟩
  have : aux_sym_2733 (aux_sym_4813 y) n 0 := ⟨show n ≤ Y by omega⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 y) N 0 := ⟨fun x => n1 x.1 x.2.1⟩
  have aux_sym_6979 : aux_sym_7951 ℂ ((aux_sym_4813 y).aux_sym_326 99) fun p : Unit × ℂ => (p.2 ^ r * N.det) ^ n - 1 := aux_sym_68 _ 99
  have : aux_sym_8737 ℂ (aux_sym_10768 y) τ 2 := ⟨aux_lem_30636 (AuxNs366.aux_sym_8548.1 Unit ℂ _ ((aux_sym_4813 y).aux_sym_8675 99) (Nat.zero_le _) (aux_sym_5 _ _ 99) () τ (·.elim)
    (aux_lem_9572 aux_sym_6979 (sub_eq_zero.2 dt) ⟨0, by simp [i.pos.ne', n0.ne']⟩)) ((aux_lem_23026 1 (aux_le_lem_1210 y 99)).trans_eq (aux_eq_lem_9196 1 1 Y))⟩
  have : aux_sym_8737 ℂ (aux_sym_10768 y) (N i a) 0 := ⟨fun _ => n1 i a⟩
  have := K.aux_sym_13 (K := ℂ) (aux_sym_10768 y) 5 (b := τ * N i a)
  exact aux_lem_7231 (this ()) e

end aux_sym_4729.aux_sym_6445.AuxNs2714
