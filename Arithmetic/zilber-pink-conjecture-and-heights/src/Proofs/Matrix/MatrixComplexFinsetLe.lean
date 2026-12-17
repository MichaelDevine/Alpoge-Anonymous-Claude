import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix28
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff5
import Proofs.IntermediateField.IntermediateFieldMatrixLinearMapEq3
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq13

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs2366
open aux_sym_6671 Matrix Finset AuxNs924 K K.P aux_sym_6671.L aux_sym_6671.LT.A
open aux_sym_6671.Lie (AuxNs2409 aux_sym_3590 aux_sym_5425)
open aux_sym_6671.Top (aux_sym_6424)

theorem aux_le_lem_2410 {N M : ℝ} (t₀ : ℝ) (h : 2 ≤ N) (e : M = 2 * N ^ 3) : ∃ a : ℤ, |(a : ℝ)| ≤ M * |t₀| + 1 ∧
    (∀ κ, 1 ≤ N * κ → 1 < κ * (N / (M * t₀ - a)) ^ 2) ∧ ∀ t κ, |κ| ≤ N → 1 ≤ N * |t - t₀| → |κ * (N / (M * t - a)) ^ 2| < 1 := by
  obtain ⟨a, a1, a2⟩ : ∃ a : ℤ, -1 ≤ M * t₀ - a ∧ M * t₀ - a < 0 := ⟨⌊M * t₀⌋ + 1, by
    push_cast; linarith [Int.floor_le (M * t₀)], by push_cast; linarith [Int.lt_floor_add_one (M * t₀)]⟩
  have aux_sym_3759 : 0 < N := by linarith
  have p : 0 < M := by rw [e]; positivity
  refine ⟨a, ?_, fun κ k => ?_, fun t κ k d => ?_⟩
  · have u := abs_mul M t₀
    rw [abs_of_pos p] at u
    exact abs_le.2 ⟨by linarith [neg_abs_le (M * t₀)], by linarith [le_abs_self (M * t₀)]⟩
  · rw [div_pow, ← mul_div_assoc, one_lt_div (sq_pos_of_ne_zero a2.ne)]
    generalize M * t₀ - a = u at a1 a2
    nlinarith [mul_le_mul_of_nonneg_right k aux_sym_3759.le]
  · have u := abs_sub_abs_le_abs_sub (M * (t - t₀)) (-(M * t₀ - a))
    rw [abs_mul, abs_of_pos p, abs_of_pos (neg_pos.2 a2), show M * (t - t₀) - -(M * t₀ - a) = M * t - a by ring] at u
    have v : 2 * N ^ 2 ≤ M * |t - t₀| := by rw [e]; nlinarith [mul_le_mul_of_nonneg_left d (sq_nonneg N)]
    have f := pow_le_pow_left₀ (sq_nonneg N) (by nlinarith : N ^ 2 ≤ |M * t - a|) 2
    rw [sq_abs] at f
    have g : |κ| * N ^ 2 < (M * t - a) ^ 2 :=
      ((mul_lt_mul_of_pos_right (k.trans_lt (by nlinarith : N < N ^ 2)) (by positivity)).trans_eq (sq _).symm).trans_le f
    rw [abs_mul, abs_sq, div_pow, ← mul_div_assoc]
    exact (div_lt_one (lt_of_le_of_lt (by positivity) g)).2 g
theorem aux_sym_472 {α : Type} {S : ℕ → Set α} (B : Finset α) (m : ∀ k, S k ⊆ S (k + 1)) (h : ∀ k, S k ⊆ B) : ∃ k ≤ #B, S (k + 1) ⊆ S k := by
  by_contra! a
  have : ∀ k ≤ #B + 1, k ≤ (S k).ncard := fun k => k.rec (fun _ => Nat.zero_le _) fun k u l =>
    (u (by omega)).trans_lt (Set.ncard_lt_ncard ⟨m k, a k (by omega)⟩ (B.finite_toSet.subset (h _)))
  have := (this _ le_rfl).trans ((Set.ncard_le_ncard (h _) B.finite_toSet).trans_eq (Set.ncard_coe_finset B))
  omega

variable {s : K.Sc} {j n r : ℕ} {L : MatrixSumStruct n} {E : aux_sym_6424} {A : aux_sym_3535 r} {J : aux_sym_3583 n ℝ} {θ : ℂ} {F G : Sc}
theorem aux_sym_7779 (c : aux_sym_270 L (s.aux_sym_326 0)) {w v : aux_sym_3583 n ℂ} (a : aux_sym_8288 (s.aux_sym_326 j) w) (b : aux_sym_8288 (s.aux_sym_326 j) v) : aux_sym_8288 (s.aux_sym_326 (j + 10)) (X L w v) := fun k =>
  aux_sym_68 (up (aux_sym_68 (up (b k)) (IntermediateFieldMatrixNs2.aux_sym_1795 c a b k))) (aux_sym_255 (aux_lem_4805 (aux_sym_6 (c := 2) (aux_sym_105 (s.aux_sym_8675 _)))) (IntermediateFieldMatrixNs2.aux_sym_1795 c (fun i => up (a i)) (IntermediateFieldMatrixNs2.aux_sym_1795 c a b) k))
section
variable (cm : aux_sym_3590 E) (h_step_28617 : θ ∈ E) (h_step_41897 : star θ = θ) (aux_sym_517 : aux_sym_1701 (s.aux_sym_326 0) θ)
include cm h_step_28617 h_step_41897 aux_sym_517
theorem aux_decl_342 (σ : aux_sym_5908) {c : ℂ} (aux_sym_9789 : c ∈ E) (cr : star c = c) (c0 : aux_sym_1701 (s.aux_sym_326 j) c) : ∃ x ∈ E, star x = x ∧ aux_sym_1701 (s.aux_sym_326 (j + 7)) x ∧
    (0 < (σ c).re → 1 < (σ c).re * (σ x).re ^ 2) ∧ ∀ ρ : aux_sym_5908, ρ θ ≠ σ θ → |(ρ c).re * (ρ x).re ^ 2| < 1 := by
  obtain ⟨N, hN⟩ : ∃ N, N = s.aux_sym_326 (j + 2) + 1 := ⟨_, rfl⟩
  have aux_sym_10648 : ∀ (z : ℂ) (t : ℝ), t = z → aux_sym_1701 (s.aux_sym_326 (j + 2)) z → |t| ≤ N ∧ (z ≠ 0 → 1 ≤ N * |t|) := by
    rintro _ t rfl u
    have := AuxNs6209.aux_sym_1298 _ _ u
    rw [Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_succ, Nat.succ_eq_add_one, ← hN] at this
    exact ⟨this.1, this.2.1⟩
  have N2 : 4 ≤ s.aux_sym_326 (j + 2) := aux_sym_105 (s.aux_sym_8675 _)
  have q : 2 * N ^ 3 * N + 1 ≤ s.aux_sym_326 (j + 3) := le_trans (by
    nlinarith [N.zero_le, (N ^ 2).zero_le, (N ^ 3).zero_le, (N ^ 4).zero_le, (N ^ 5).zero_le])
    ((aux_sym_32 (a := N + 1) (b := 5) (by omega) (by omega)).trans (s.aux_sym_212 (j + 2) 1))
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * N ^ 3 := ⟨_, rfl⟩
  have h_step_33397 := fun ρ => complex_eq_lem_451 cm ρ h_step_28617 h_step_41897
  have rc := fun ρ : aux_sym_5908 => aux_sym_10648 _ _ (complex_eq_lem_451 cm ρ aux_sym_9789 cr) (up (aux_sym_2284 ρ.toRingHom c0))
  obtain ⟨a, a1, a2, a3⟩ := aux_le_lem_2410 (N := N) (M := M) (σ θ).re (by exact_mod_cast (by omega : 2 ≤ N)) (by exact_mod_cast hM)
  have M0 : 0 < M := hM ▸ Nat.mul_pos two_pos (Nat.pow_pos (by omega))
  rw [← hM] at q
  have k : ∀ ρ : aux_sym_5908, (ρ (N / (M * θ - a))).re = N / (M * (ρ θ).re - a) := fun ρ => by
    rw [map_div₀, map_sub, map_mul, map_natCast, map_natCast, map_intCast, ← h_step_33397]; norm_cast
  refine ⟨N / (M * θ - a), div_mem (natCast_mem E N) (sub_mem (mul_mem (natCast_mem E M) h_step_28617) (intCast_mem E a)), by simp [h_step_41897],
    aux_sym_255 (up (aux_sym_6 (j := j + 3) (by nlinarith))) (aux_lem_4805 (aux_sym_6682 (aux_sym_255 (aux_sym_6 (j := j + 3) (by nlinarith)) (up aux_sym_517)) (up (aux_sym_5578 (j := j + 3) ?_)))),
    fun p => ?_, fun ρ d => ?_⟩
  · have := a1.trans (add_le_add_left (mul_le_mul_of_nonneg_left (aux_sym_10648 _ _ (h_step_33397 σ) (up (aux_sym_2284 σ.toRingHom aux_sym_517))).1 M.cast_nonneg) 1)
    exact le_trans (by exact_mod_cast this) (Int.ofNat_le.2 q)
  · rw [k]; exact a2 _ (abs_of_pos p ▸ (rc σ).2 fun z => p.ne' (congrArg Complex.re z))
  · rw [k]
    exact a3 _ _ (rc ρ).1 ((aux_sym_10648 (ρ θ - σ θ) _ (by rw [Complex.ofReal_sub, h_step_33397, h_step_33397]) (aux_sym_6682 (up (aux_sym_2284 ρ.toRingHom aux_sym_517))
      (up (aux_sym_2284 σ.toRingHom aux_sym_517)))).2 (sub_ne_zero.2 d))
theorem aux_sym_302 (h_step_18029 : ∀ σ ρ : aux_sym_5908, σ θ = ρ θ → LT.A.aux_sym_360 E σ ρ) (c : aux_sym_270 L (s.aux_sym_326 0)) (aux_sym_5952 : J ∈ aux_sym_8060 L) (P : AuxNs2409 L J E A ⊤) (f : P.aux_sym_142)
    (h : ∀ i, aux_sym_8288 (s.aux_sym_326 j) (P.e i) ∧ aux_sym_8288 (s.aux_sym_326 j) (P.f i)) (σ₀ : aux_sym_5908) (i : Fin r) : ∃ J' ∈ aux_sym_94 L J, ∃ P' : AuxNs2409 L J' E A ⊤, P'.aux_sym_142 ∧
      (∀ k, aux_sym_8288 (s.aux_sym_326 (j + 34)) (P'.e k) ∧ aux_sym_8288 (s.aux_sym_326 (j + 34)) (P'.f k)) ∧ (∀ k, P'.μ σ₀ k = P.μ σ₀ k - A k i * P.μ σ₀ i) ∧
      ∀ σ, ¬ LT.A.aux_sym_360 E σ σ₀ → P'.μ σ = P.μ σ := by
  have t := aux_sym_9805 P
  obtain ⟨k, o⟩ := Function.ne_iff.1 (t.aux_sym_1305 i)
  have c0 : aux_sym_1701 (s.aux_sym_326 (j + 1)) (P.c i) := by
    rw [(eq_mul_inv_iff_mul_eq₀ o).2 (congrFun (P.mem i).2.2 k).symm]
    exact aux_sym_255 (aux_sym_212 ((h i).1 k)) (aux_lem_4805 ((h i).2 k))
  obtain ⟨x, x1, aux_sym_9368, x0, aux_sym_9616, aux_sym_647⟩ := aux_decl_342 cm h_step_28617 h_step_41897 aux_sym_517 σ₀ (t.aux_sym_9789 i cm) (t.aux_decl_24 i) c0
  exact aux_lem_5119 cm aux_sym_5952 P f σ₀ i x1 aux_sym_9368 aux_sym_9616 (fun ρ p => aux_sym_647 ρ (mt (h_step_18029 _ _) p)) h fun v u => ⟨fun k => up (u k),
    aux_sym_7779 c (fun k => up (aux_sym_255 (aux_sym_255 (up c0) x0) (up ((h i).2 k)))) (aux_sym_7779 c (fun k => aux_sym_255 (aux_sym_255 (up x0) (aux_lem_4805 (aux_sym_6682 aux_sym_9003 (aux_sym_255 (up c0)
      (aux_sym_9765 x0 (aux_sym_105 (s.aux_sym_8675 _))))))) (up ((h i).1 k))) fun k => up (u k))⟩
end

theorem move (h : aux_sym_10637 F G) (aux_sym_6199 : auxDef_10206 F) (pj : aux_sym_8800 F) : auxDef_899 G := fun D E r A P R ⟨b, c, _⟩ cm sp aux_sym_4002 μ w hμ => by
  classical
  obtain ⟨θ, h_step_28617, aux_sym_517, -, h_step_41897, h_step_18029, T, aux_sym_8380, T1, aux_sym_1183⟩ := ((aux_sym_6199 R E b sp.1).2.2.2.2 cm).2.2
  let g := aux_sym_6872 h.1 b
  let s := aux_decl_436 0 (g.aux_sym_8675 1)
  have sl : ∀ j, aux_sym_9112 (g.aux_sym_326 j) D.L := fun j => ⟨g.aux_sym_8675 j, c.1.trans (g.up j.zero_le), fun p q t =>
    (c.2 p q t).trans (Int.ofNat_le.2 (g.up j.zero_le))⟩
  let Q := fun k ν => ∃ y ∈ aux_sym_94 D.L D.y₀, ∃ P' : AuxNs2409 D.L y E A ⊤, P'.aux_sym_142 ∧
    (∀ i, aux_sym_8288 (s.aux_sym_326 (34 * k)) (P'.e i) ∧ aux_sym_8288 (s.aux_sym_326 (34 * k)) (P'.f i)) ∧ P'.μ = ν
  have ex : ∀ {y} (P' : AuxNs2409 D.L y E A ⊤) (ν : aux_sym_5908 → Fin r → ℤ), (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → ν σ' = -ν σ) →
      (∀ σ ∈ T, P'.μ σ = ν σ) → P'.μ = ν := fun P' ν u v => funext fun ρ => by
    obtain ⟨σ, m, p⟩ := T1 ρ
    rcases (h_step_18029 _ _ p).aux_sym_105 cm with k | k
    · rw [aux_lem_13469 P' k, v σ m]
      exact neg_injective ((u σ (σ.trans aux_sym_4629) fun _ _ => rfl).symm.trans (u ρ _ fun u v => congrArg star (k u v).symm))
    · rw [aux_eq_lem_13864 P' k, v σ m, u σ ρ k]
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := aux_sym_472 (S := fun k => (fun ν (p : T × Fin r) => ν p.1 p.2) '' {ν | Q k ν})
    (Fintype.piFinset fun _ => Icc (-1 : ℤ) 1) (fun k => Set.image_mono fun ν ⟨y, aux_sym_2778, P', a, u, e⟩ =>
      ⟨y, aux_sym_2778, P', a, fun i => ⟨fun l => up ((u i).1 l), fun l => up ((u i).2 l)⟩, e⟩) fun k => by
    rintro _ ⟨_, ⟨y, aux_sym_2778, P', -, -, rfl⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun p => have := Top.U.box P' (connectedComponentIn_subset _ _ aux_sym_2778) p.1
      mem_Icc.2 ⟨this.1 p.2, this.2 p.2⟩
  have word : ∀ ν, Q k ν → ∀ σ₀ ξ, aux_sym_5425 A (ν σ₀) ξ → ∃ ν', Q k ν' ∧ ν' σ₀ = ξ ∧ ∀ σ, ¬ LT.A.aux_sym_360 E σ σ₀ → ν' σ = ν σ := by
    rintro ν q σ₀ _ ⟨m, o, rfl⟩
    induction o with
    | z => exact ⟨ν, q, by simp, fun _ _ => rfl⟩
    | s m i _ ih =>
      obtain ⟨_, ⟨y, aux_sym_2778, P', a, u, rfl⟩, e, d⟩ := ih
      obtain ⟨z, aux_sym_7014, P'', a', u', b', c'⟩ := aux_sym_302 (s := s) cm h_step_28617 h_step_41897 aux_sym_517 h_step_18029 (sl 1).2 (connectedComponentIn_subset _ _ aux_sym_2778) P' a u σ₀ i
      obtain ⟨_, ⟨y', y2, P₃, a₃, u₃, rfl⟩, v⟩ := aux_sym_5555 ⟨_, ⟨z, aux_mem_lem_2612 aux_sym_2778 aux_sym_7014, P'', a', u', rfl⟩, rfl⟩
      refine ⟨_, ⟨y', y2, P₃, a₃, u₃, ex P₃ P''.μ (fun _ _ => aux_eq_lem_13864 P'') fun σ m => funext fun l => congrFun v (⟨σ, m⟩, l)⟩,
        funext fun j => ?_, fun σ p => (c' σ p).trans (d σ p)⟩
      rw [b', e, vecMul_transpose, mulVec_add, ← sub_sub]
      exact congrArg _ (dotProduct_single (A j) _ i).symm
  have aux_sym_7933 : R ≤ s.aux_sym_326 (34 * k) := (g.up (i := 0) (j := 1)).trans (s.up (i := 0))
  have ind : ∀ T' ⊆ T, ∃ ν, Q k ν ∧ ∀ σ ∈ T, ν σ = if σ ∈ T' then μ σ else P.μ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨_, ⟨_, mem_connectedComponentIn D.mem, P, aux_sym_4002, fun i => ⟨fun l => aux_sym_8505 ((sp.2 i).1 l) aux_sym_7933,
        fun l => aux_sym_8505 ((sp.2 i).2 l) aux_sym_7933⟩, rfl⟩, by simp⟩
    | insert σ T' d ih =>
      intro o
      obtain ⟨m, o⟩ := insert_subset_iff.1 o
      obtain ⟨ν, q, e⟩ := ih o
      obtain ⟨ν', q', b', c'⟩ := word ν q σ (μ σ) (by rw [e σ m, if_neg d]; exact w σ)
      refine ⟨ν', q', fun ρ k => ?_⟩
      obtain rfl | v := eq_or_ne ρ σ
      · rw [b', if_pos (mem_insert_self _ _)]
      · simp only [c' ρ fun p => v (aux_sym_1183 ρ k σ m (p θ h_step_28617 h_step_41897)), e ρ k, mem_insert, v, false_or]
  obtain ⟨_, ⟨y, aux_sym_2778, P', a, u, rfl⟩, e⟩ := ind T subset_rfl
  have l : s.aux_sym_326 (34 * k) ≤ g.aux_sym_326 3 := by
    have r1 : r ≤ g.aux_sym_326 1 := (pj D R _ E r A ⊤ P ⟨b, c⟩ (mem_connectedComponentIn D.mem) cm sp).1.trans (sl 1).2.1
    have aux_sym_8407 : 65536 ≤ aux_sym_9569 (g.aux_sym_326 1) := (g.aux_sym_8675 1).trans (aux_le_lem_10351 _)
    have aux_sym_3657 : k ≤ aux_sym_9569 (aux_sym_9569 (g.aux_sym_326 1)) := aux_sym_5336.trans (le_trans (by simp) (aux_sym_32 (a := 3) (by omega)
      ((aux_sym_351 (x := g.aux_sym_326 1) aux_sym_8380 r1).trans (Nat.le_add_right _ _))))
    have aux_sym_7014 := (aux_le_lem_10351 (g.aux_sym_326 1)).trans (aux_le_lem_10351 _)
    have aux_sym_619 := aux_sym_351 (a := 35) (le_trans (by omega) (aux_le_lem_10351 (aux_sym_9569 (g.aux_sym_326 1)))) le_rfl
    exact (aux_le_lem_3177 4 _ _).trans ((ack_le_ack (by omega) (le_trans (by omega : g.aux_sym_326 1 + 34 * k ≤ _) (aux_sym_619.trans (g.aux_sym_212 1 3)))).trans
      ((aux_decl_362 h.1 (g.aux_sym_326 2)).trans (g.aux_decl_289 2).ge))
  have p : ∀ X, g.aux_sym_326 3 ≤ X → aux_sym_5458 X P' := fun X o => ⟨AuxNs367.up sp.1 (aux_sym_7933.trans (l.trans o)), fun i =>
    ⟨fun t => aux_sym_8505 ((u i).1 t) (l.trans o), fun t => aux_sym_8505 ((u i).2 t) (l.trans o)⟩⟩
  exact ⟨y, aux_sym_2778, P', a, ex P' μ hμ fun σ m => (e σ m).trans (if_pos m), p _ (fin h b 3), fun t => aux_sym_8505
    ((pj D _ y E r A ⊤ P' (sl 3) aux_sym_2778 cm (p _ le_rfl)).2.2.2 aux_lem_29828 t) ((g.aux_decl_289 3).ge.trans (fin h b 4))⟩
end aux_sym_4729.aux_sym_5021.AuxNs2366
