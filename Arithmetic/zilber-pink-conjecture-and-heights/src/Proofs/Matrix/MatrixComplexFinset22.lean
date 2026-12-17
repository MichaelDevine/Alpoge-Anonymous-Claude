import Proofs.MvPolynomial.MvpolyMatrixComplex65
import Proofs.MvPolynomial.MvpolyMatrixSubgroup25

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs674
open aux_sym_6671 aux_sym_4729.K aux_sym_4729.AuxNs924 Matrix aux_sym_6671.aux_sym_7188.K aux_sym_6671.aux_sym_6529.AuxNs5161 aux_sym_6671.aux_sym_6529.aux_sym_7990
open aux_sym_9078 (aux_sym_5591)
open W (aux_sym_816 aux_sym_1372 AuxNs79 matrixDef_334 aux_decl_190)
variable {D : AuxStruct54} {t α : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ} {B B' N M k k' : ℕ} {f g : aux_sym_3583 D.n ℝ → ℂ}
def aux_sym_3628 (t : aux_sym_5046 D.n ℚ) (B : ℕ) (y : aux_sym_3583 D.n ℝ) : Prop := ∃ l, aux_sym_10278.aux_sym_10258 D B t l ∧ aux_sym_816 l y = y ∧ W.aux_sym_5458 D B y
def AuxNs236 (M k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) : Prop := D.AuxStruct153 M k f ∧ ∃ y ∈ D.X, f y ≠ 0
theorem aux_sym_3628.mono (h : aux_sym_3628 t B y) (l : B ≤ B') : aux_sym_3628 t B' y := h.imp fun _ u => ⟨aux_lem_30871 u.1 l, u.2.1, aux_lem_29261 u.2.2 l⟩
theorem aux_sym_3628.aux_sym_208 (h : aux_sym_3628 t B y) : y ∈ D.X := h.elim fun _ u => u.2.2.1.1
theorem aux_sym_3628.aux_sym_192 (gp : aux_sym_10278.auxDef_144) (a : D.AuxNs199 D α) (m : aux_sym_1372 α ∈ W.aux_sym_11009 D) (d : matrixDef_334 N α) (d' : matrixDef_334 N α⁻¹) (h : aux_sym_3628 t B y) (l : N * B ≤ B')
    (l' : B * N ^ 2 * N ≤ B') : aux_sym_3628 t B' (aux_sym_816 α y) := by
  obtain ⟨u, ⟨β, ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩, e⟩, e', s⟩ := h
  have i := mul_eq_one_comm.1 (aux_decl_695 a)
  exact ⟨α * u * α⁻¹, ⟨α * β, ⟨aux_lem_28435 a aux_sym_8407, (congrArg (· ∈ W.aux_sym_11009 D) (L.aux_eq_lem_15563 α β)).mpr (((gp D).2.2.1 _ m).2.2 _ aux_sym_6691),
    aux_lem_9774 (aux_lem_296 d aux_sym_5404) l⟩, by rw [mul_assoc, ← mul_assoc α⁻¹, i, one_mul, mul_assoc, e, mul_assoc]⟩,
    by rw [← aux_eq_lem_8987, mul_assoc, i, mul_one, aux_eq_lem_8987, e'], aux_lem_29261 (aux_lem_21359 a d d' s) l'⟩
theorem AuxNs236.mul (aux_sym_1028 : aux_sym_7188.complexDef_243) (h : AuxNs236 M k f) (h' : AuxNs236 M k' g) : AuxNs236 M (k + k') fun y => f y * g y := ⟨aux_lem_6664 h.1 h'.1, by_contra fun n =>
  (aux_sym_10829 aux_sym_1028 h.1.1.1 h'.1.1.1 fun y m => by_contra fun z => n ⟨y, m, z⟩).elim (fun u => h.2.elim fun y m => m.2 (u y m.1))
    fun u => h'.2.elim fun y m => m.2 (u y m.1)⟩
theorem aux_lem_22914 (h : D.AuxStruct153 M k f) (h' : D.AuxStruct153 M k g) : D.AuxStruct153 M k fun y => f y - g y :=
  ⟨(aux_sym_10665.P.aux_sym_10006 D).sub_mem h.1 h'.1, fun γ hγ y hy => by simp only [h.2 γ hγ y hy, h'.2 γ hγ y hy]; ring⟩
theorem of_complex_lem_585 {w r : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} (E : AuxNs79 D M w z B) (l : B ≤ B') : AuxNs79 D M w z B' :=
  ⟨⟨E.pos.1, E.pos.2.1, E.pos.2.2.1, E.pos.2.2.2.1, E.pos.2.2.2.2.trans l⟩, E.aux_sym_4243, E.sep, E.aux_sym_8220, E.int, fun M' k n f a b c =>
    (E.dim M' k n f a b c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)), E.aux_sym_8427, E.aux_sym_722, E.aux_sym_10814⟩
theorem aux_lem_969 (h : AuxNs4330 B α) : matrixDef_334 B.factorial α := ⟨_, B.factorial_pos, le_rfl, fun i j =>
  Nat.dvd_factorial (α i j).den_pos ((AuxNs366.aux_sym_1298 B _ (AuxNs6209.aux_sym_2284 (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1⟩
theorem aux_decl_721 {F : ℕ → ℕ} (g : AuxStruct114 F) (b : aux_sym_6058 B) : ∃ s : Sc, (∀ j, s.aux_sym_326 j = F^[j] B) ∧ (∀ j, F (s.aux_sym_326 j) = s.aux_sym_326 (j + 1)) ∧
    ∀ i j k, k ≤ 9 * i → A k (s.aux_sym_326 j) ≤ s.aux_sym_326 (i + j) := ⟨aux_sym_6872 g b, fun _ => rfl, fun j => ((aux_sym_6872 g b).aux_decl_289 j).symm, fun i j _ h =>
  (aux_sym_4136 g h _).trans_eq (Function.iterate_add_apply F i j B).symm⟩

theorem aux_sym_2442 : auxDef_2624 := fun aux_sym_1028 gp iso aux_sym_5205 aux_sym_8914 aux_sym_6588 aux_sym_8119 aux_sym_2715 aux_sym_2316 F g D R Q ⟨t, Z⟩ B hB M L => by
  have lv : ∀ {M b}, 0 < M → 3 ∣ M → M ^ D.n ^ 2 ≤ b → aux_sym_10278.AuxNs5727 D (D.aux_sym_5807 M) b := fun p d i => ⟨(aux_sym_5190 p d).1, (aux_sym_5190 p d).2.1, (aux_sym_5190 p d).2.2.trans i⟩
  have aux_sym_8367 : ∀ b, B ≤ b → ∀ {M k k' f V}, 0 < M → 3 ∣ M → M ^ D.n ^ 2 ≤ b → k + k' ≤ b → D.AuxStruct153 M k f → AuxNs236 M k' V →
      (∀ y, aux_sym_3628 t (F b) y ∧ V y ≠ 0 → f y = 0) → ∀ y ∈ D.X, f y = 0 := fun b hb M k k' f V p d i aux_sym_2730 a v h =>
    (aux_sym_10829 aux_sym_1028 a.1.1 v.1.1.1 ((Z b (le_trans hB hb)).1 _ _ aux_sym_2730 _ (lv p d i) (aux_iff_lem_1079.2 (aux_lem_6664 a v.1)) fun l y m e s =>
      mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => h y ⟨⟨l, m, e, s⟩, n⟩))).resolve_right fun n => v.2.elim fun y m => m.2 (n y m.1)
  obtain ⟨w, em, aux_sym_5578⟩ := (Z B hB).2 M L
  obtain ⟨s₀, e₀, h_step_16407, -⟩ := aux_decl_721 g (le_trans Q.sd.1 hB)
  have b₀ : ∀ j, B ≤ s₀.aux_sym_326 j := fun j => (e₀ 0).ge.trans s₀.up
  obtain ⟨r, z, u, v, li, sp, k, n, p⟩ := aux_sym_5578 (F (s₀.aux_sym_326 3)) ((b₀ _).trans_eq (h_step_16407 3).symm)
  have E := em r z li sp
  refine ⟨w, r, z, of_complex_lem_585 E (((e₀ 1).ge.trans s₀.up).trans_eq (e₀ 99)), fun B' hB' y cm => ?_⟩
  obtain ⟨s, e, aux_sym_6786, aux_sym_6198⟩ := aux_decl_721 g (le_trans Q.sd.1 (le_trans hB hB'))
  have aux_sym_9323 : ∀ j, s₀.aux_sym_326 j ≤ s.aux_sym_326 j := fun j => (e₀ j).trans_le ((g.mono.iterate j hB').trans_eq (e j).symm)
  have b : ∀ j, B ≤ s.aux_sym_326 j := fun j => (b₀ j).trans (aux_sym_9323 j)
  have aux_sym_8370 : R ≤ B' := le_trans hB hB'
  obtain ⟨α, a1, a2, N⟩ := aux_sym_2316 D B' y ⟨le_trans Q.sd.1 aux_sym_8370, ⟨Q.sd.2.1.1.trans aux_sym_8370, fun i j k => (Q.sd.2.1.2 i j k).trans (Nat.cast_le.2 aux_sym_8370)⟩,
    fun i => aux_sym_8505 (Q.sd.2.2 i) aux_sym_8370⟩ cm
  have : aux_sym_2733 s (A 20 B') 3 := ⟨(aux_sym_4136 g (n := 3) (by omega) B').trans_eq (e 3).symm⟩
  obtain ⟨q, j, q0, ql, aux_sym_3336, hs⟩ := aux_sym_8119 D α _ N.1.1 (aux_lem_969 a1) (aux_lem_969 a2)
  have mv : ∀ {x}, aux_sym_3628 t (F (s.aux_sym_326 17)) x → aux_sym_3628 t (s.aux_sym_326 21) x ∧ aux_sym_3628 t (s.aux_sym_326 21) (aux_sym_816 α x) := fun h => by
    rw [aux_sym_6786] at h
    exact ⟨h.mono s.up, h.aux_sym_192 gp N.1.1 N.2.1 (aux_lem_969 a1) (aux_lem_969 a2) (aux_sym_5 s _ _) (aux_sym_5 s _ _)⟩
  have : aux_sym_2733 s q 5 := ⟨ql.trans (aux_sym_5 s _ _)⟩
  have n₀ : aux_sym_2733 s₀ D.n 0 := ⟨Q.sd.2.1.1.trans (le_trans hB (b₀ 0))⟩
  have m₀ : aux_sym_2733 s₀ M 0 := ⟨L.2.2.trans (b₀ 0)⟩
  have : aux_sym_2733 s D.n 0 := ⟨n₀.le.trans (aux_sym_9323 0)⟩
  have : aux_sym_2733 s (aux_decl_190 D) 0 := ⟨aux_le_lem_2449.trans (aux_sym_5 s _ _)⟩
  have : aux_sym_2733 s M 0 := ⟨m₀.le.trans (aux_sym_9323 0)⟩
  have L₁ : AuxNs34 (M * q) (s.aux_sym_326 6) := ⟨mul_pos L.1 q0, L.2.1.mul_right q, aux_sym_5 s _ _⟩
  obtain ⟨w₁, em₁, h_step_22025⟩ := (Z _ (le_trans hB (b 6))).2 _ L₁
  obtain ⟨r₁, z₁, u₁, v₁, h_step_37130, h_step_18084, k₁, n₁, p₁⟩ := h_step_22025 (s.aux_sym_326 21) s.up
  obtain ⟨r', z', u', v', h_step_19150, h_step_34343, k', n', p'⟩ := aux_sym_5578 (s.aux_sym_326 21) (b 21)
  have E₁ := em₁ _ _ h_step_37130 h_step_18084
  have E' := em _ _ h_step_19150 h_step_34343
  replace n : AuxNs236 M u v := ⟨aux_iff_lem_1079.1 n.1, n.2⟩
  replace n' : AuxNs236 M u' v' := ⟨aux_iff_lem_1079.1 n'.1, n'.2⟩
  replace n₁ : AuxNs236 (M * q) u₁ v₁ := ⟨aux_iff_lem_1079.1 n₁.1, n₁.2⟩
  replace p : ∀ x, aux_sym_3628 t (F (s₀.aux_sym_326 3)) x → v x ≠ 0 → aux_sym_1633 (s.aux_sym_326 22) (z x) := fun x ⟨l, c⟩ h =>
    aux_lem_1680 (p l x c.1 c.2.1 c.2.2 h) (by rw [h_step_16407, h_step_16407]; exact (aux_sym_9323 _).trans s.up)
  replace p' : ∀ x, aux_sym_3628 t (s.aux_sym_326 21) x → v' x ≠ 0 → aux_sym_1633 (s.aux_sym_326 22) (z' x) := fun x ⟨l, c⟩ h => aux_lem_1680 (p' l x c.1 c.2.1 c.2.2 h) (aux_sym_6786 21).le
  replace p₁ : ∀ x, aux_sym_3628 t (s.aux_sym_326 21) x → v₁ x ≠ 0 → aux_sym_1633 (s.aux_sym_326 22) (z₁ x) := fun x ⟨l, c⟩ h => aux_lem_1680 (p₁ l x c.1 c.2.1 c.2.2 h) (aux_sym_6786 21).le
  clear em em₁ aux_sym_5578 h_step_22025 Z h_step_37130 h_step_18084 li
  have f₀ : ∀ {x}, x ≤ F B → aux_sym_2733 s₀ x 1 ∧ aux_sym_2733 s x 1 := fun h => ⟨⟨h.trans (e₀ 1).ge⟩, ⟨(h.trans (e₀ 1).ge).trans (aux_sym_9323 1)⟩⟩
  obtain ⟨⟨_, _⟩, ⟨-, _⟩, ⟨-, _⟩, ⟨_, -⟩, _, _⟩ := And.intro (f₀ (le_of_add_le_left E.pos.2.2.2.2)) (And.intro (f₀ (le_of_add_le_right
    E.pos.2.2.2.2)) (And.intro (f₀ (le_of_add_le_right E'.pos.2.2.2.2)) (And.intro (f₀ k) (f₀ k'))))
  have : aux_sym_2733 s w₁ 7 := ⟨(le_of_add_le_left E₁.pos.2.2.2.2).trans (aux_sym_6786 6).le⟩
  have : aux_sym_2733 s r₁ 7 := ⟨(le_of_add_le_right E₁.pos.2.2.2.2).trans (aux_sym_6786 6).le⟩
  have : aux_sym_2733 s u₁ 7 := ⟨k₁.trans (aux_sym_6786 6).le⟩
  have aux_sym_3354 : ∀ x ∈ D.X, aux_sym_816 α x ∈ D.X := N.1.1.2.2.2
  have hy : y ∈ D.X := cm.1.1
  have aux_sym_874 : ∀ x ∈ D.X, aux_sym_5591 (z' (aux_sym_816 α x)) (j x ^ w • z' (aux_sym_816 α x)) := fun x hx => ⟨_, pow_ne_zero _ (aux_sym_3336 x hx), rfl⟩
  obtain ⟨aux_sym_4711, fx⟩ := aux_sym_2715 D M w r' z' (fun x => j x ^ w • z' (aux_sym_816 α x)) _ _ _ _ z₁ _ α y hy E' E₁ N (dvd_mul_right _ _) ⟨fun i => (hs M w _ (E'.aux_sym_4243 i)).1, fun k f h => by
    obtain ⟨G, g1, g2⟩ := (hs _ _ f h).2
    obtain ⟨C, hC⟩ := (aux_lem_31485 E' (mul_pos L₁.1 q0) ((dvd_mul_right _ _).mul_right _)).2 k G g1
    refine ⟨C, fun x hx => ?_⟩
    rw [g2 x hx, norm_mul, norm_smul, mul_pow, norm_pow, norm_pow, ← pow_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC _ (aux_sym_3354 x hx)) (by positivity)⟩ aux_sym_874
  obtain ⟨nz, ind, -⟩ := aux_sym_8914 D _ _ _ _ L₁.1 L₁.2.1 (Nat.add_pos_left E₁.pos.2.2.2.1 _) aux_sym_4711
  have V : AuxNs236 (M * q) (u₁ + (u' + u')) fun x => v₁ x * (v' x * (j x ^ u' * v' (aux_sym_816 α x))) :=
    n₁.mul aux_sym_1028 (AuxNs236.mul aux_sym_1028 ⟨aux_lem_14267 n'.1 (dvd_mul_right _ _), n'.2⟩ ⟨(hs M u' _ n'.1).1, n'.2.elim fun x m =>
      have c : aux_sym_816 α⁻¹ x ∈ D.X := (aux_lem_29732 N.1.1).2.2.2 x m.1
      ⟨_, c, mul_ne_zero (pow_ne_zero _ (aux_sym_3336 _ c)) (by
        rw [← aux_eq_lem_8987, aux_decl_695 N.1.1, show aux_sym_816 1 x = x from (congrArg (· *ᵥ x) aux_sym_6671.L.aux_eq_lem_4667).trans (one_mulVec x)]; exact m.2)⟩⟩)
  have aux_sym_7769 := aux_sym_6588 D (D.aux_sym_5807 (M * q)) _ _ _ (s.aux_sym_326 9) (s.aux_sym_326 14) (s.aux_sym_326 23) {x | aux_sym_3628 t (F (s.aux_sym_326 17)) x ∧ v₁ x * (v' x * (j x ^ u' * v' (aux_sym_816 α x))) ≠ 0}
    (fun _ h => h.1.aux_sym_208) (s.aux_sym_8675 _) (aux_sym_5 s _ _) s.up (aux_sym_5 s _ _) (fun i => aux_iff_lem_1079.2 (aux_sym_4711.1 i))
    (fun k n f c d => (Q.dim (s.aux_sym_326 8) (le_trans hB (b 8)) _ k n f (lv L₁.1 L₁.2.1 (aux_sym_5 s _ _)) c d).trans_eq (by rw [aux_sym_6786])) ind
    (fun x h => have c := right_ne_zero_of_mul h.2
      aux_lem_1680 (aux_lem_10519 (s.aux_sym_8675 22) (nz x h.1.aux_sym_208) (p₁ x (mv h.1).1 (left_ne_zero_of_mul h.2)) (p' x (mv h.1).1 (left_ne_zero_of_mul c))
        (aux_lem_29780 (p' _ (mv h.1).2 (right_ne_zero_of_mul (right_ne_zero_of_mul c))) (aux_sym_874 x h.1.aux_sym_208))) (aux_sym_6198 1 22 1 (by omega)))
    fun i hi f c h => have : aux_sym_2733 s i 14 := ⟨hi⟩
      aux_sym_8367 (s.aux_sym_326 17) (b 17) L₁.1 L₁.2.1 (aux_sym_5 s _ _) (aux_sym_5 s _ _) (aux_iff_lem_1079.1 c) V h
  have ay : aux_sym_1633 (s.aux_sym_326 26) (z' y) := aux_lem_1680 (of_complex_eventually_lem_7 (s.aux_sym_8675 24) (aux_sym_5 s _ _) (aux_sym_5 s _ _) iso (P.aux_lem_13039 aux_sym_7769 (aux_sym_6198 1 23 1 (by omega))) (aux_sym_1398 E₁ hy) (aux_sym_1398 E' hy)
    fun c₁ c aux_sym_1323 q => ⟨of_complex_lem_271 hy (aux_lem_7535 aux_sym_1323 q (aux_sym_283 (aux_sym_6886 (aux_sym_874 y hy)) (N.2.2.1.symm ▸ q))), fx c₁ c aux_sym_1323 q⟩) (aux_sym_6198 2 24 16 (by omega))
  clear aux_sym_7769 fx aux_sym_4711 V nz ind
  choose L₀ hL using fun i => h_step_34343.2 _ (E.aux_sym_4243 i)
  replace hL : ∀ x ∈ D.X, z x = of L₀ *ᵥ z' x := fun x hx => funext fun i => hL i x hx
  obtain ⟨T, t1, t2, aux_sym_9222⟩ := matrix_complex_ne_zero_lem_7 (S := {x | aux_sym_3628 t (F (s₀.aux_sym_326 3)) x ∧ v x * v' x ≠ 0}) (s.aux_sym_8675 22) (aux_sym_5 s _ _) (aux_sym_5 s _ _)
    (fun x h => ⟨p x h.1 (left_ne_zero_of_mul h.2), p' x (h.1.mono (by rw [h_step_16407]; exact (aux_sym_9323 _).trans s.up)) (right_ne_zero_of_mul h.2)⟩)
    (fun h => aux_sym_1398 E hy (by rw [hL y hy, h, zero_mulVec])) fun x h => hL x h.1.aux_sym_208
  have aux_sym_8806 : ∀ i, D.AuxStruct153 M w fun x => (T *ᵥ z' x) i := fun i => sum_of_finset_lem_4 Finset.univ fun l _ => of_complex_lem_757 (T i l) (E'.aux_sym_4243 l)
  obtain ⟨τ, hτ⟩ := aux_sym_5205 D _ _ w r (fun x => T *ᵥ z' x) z (aux_sym_5190 L.1 L.2.1) (fun i => ⟨aux_iff_lem_1079.2 (aux_sym_8806 i), aux_iff_lem_1079.2 (E.aux_sym_4243 i)⟩)
    ⟨E.pos.2.2.2.1, fun i f h => aux_sym_6529.aux_sym_6270.aux_le_lem_1097 (E.int 3 i f three_pos h)⟩ fun x hx i l => sub_eq_zero.1
      (aux_sym_8367 (s₀.aux_sym_326 3) (b₀ 3) L.1 L.2.1 (aux_sym_5 s₀ _ _) (aux_sym_5 s₀ _ _) (aux_lem_22914 (aux_lem_6664 (aux_sym_8806 i) (E.aux_sym_4243 l)) (aux_lem_6664 (aux_sym_8806 l) (E.aux_sym_4243 i))) (n.mul aux_sym_1028 n')
        (fun x h => sub_eq_zero.2 (aux_sym_9222 x h i l)) x hx)
  have pa : aux_sym_5591 (z y) (T *ᵥ z' y) := ⟨τ, fun h => t1 (Matrix.ext fun i => Fintype.linearIndependent_iff.1 h_step_19150 (T i) (funext fun x => by
    have := congrFun (hτ x x.2) i
    rw [h, zero_smul] at this
    exact (Finset.sum_apply _ _ _).trans this)), hτ y hy⟩
  exact aux_lem_1680 (aux_lem_29780 (of_matrix_complex_lem_8 (s.aux_sym_8675 26) (aux_sym_5 s _ _) (fun i => aux_sym_8505 (t2 i) ((aux_sym_6198 1 22 4 (by omega)).trans s.up)) ay (aux_sym_2030 pa (aux_sym_1398 E hy))) (aux_sym_6886 pa))
    (((aux_sym_6198 1 26 1 (by omega)).trans s.up).trans_eq (e 99))

end aux_sym_4729.aux_sym_6445.AuxNs674
