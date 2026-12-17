module

public import Proofs.Matrix.MatrixDetAlgHomEq2

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs5490
open aux_sym_10033 aux_sym_10033.AuxNs5490 AuxStruct26.Sub aux_sym_3844 AuxNs2070 aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P : AuxNs1909 p M) {n : ℕ}

theorem aux_le_lem_8658 : P.E n ≤ aux_decl_49 P n 0 := fun _ hx =>
  ⟨hx, (aux_iff_lem_857 _ _).2 fun m => by simpa using ((aux_iff_lem_468 P).1 hx).1 m⟩

theorem aux_eq_zero_lem_1391 {x : aux_sym_87 n → M.W} (hx : x ∈ (aux_decl_49 P n (n + 1)).1) {m : aux_sym_87 n} (hm : m.1 0 = 0) :
    x m = 0 := by
  have := (aux_iff_lem_857 _ _).1 hx.2 m
  simp only [hm, Nat.cast_zero, sub_zero, Nat.zero_lt_succ, ite_true, P.c.int.2.2] at this
  exact congrFun (aux_sym_334.1 this) ()

theorem aux_eq_lem_3083 : aux_decl_49 P 0 1 = ⊥ := le_bot_iff.1 fun _ hx => aux_sym_334.2 <| funext fun m =>
  aux_eq_zero_lem_1391 P hx (by have := aux_eq_lem_12824 1 m; simp only [Equiv.Perm.one_apply] at this; omega)

theorem mem_of_matrix_det_lem {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : aux_sym_87 (n + 1) → M.W} (hx : x ∈ (matrixDef_254 g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (matrixDef_254 g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun i => by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) i
    rw [Matrix.mul_apply, h₁] at this
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using this
  have e := eq_of_matrix_lem_342 hinv h₀
  rw [eq_of_matrix_det_lem_37 hg] at e
  refine ⟨y ∘ up 1, (aux_iff_lem_857 _ _).2 fun m => ?_, ?_⟩
  · simpa [aux_eq_lem_6792] using (aux_iff_lem_857 _ _).1 hy (up 1 m)
  · rw [e, aux_sym_2966, ← eq_of_matrix_lem_70, Matrix.nonsing_inv_mul g hg.isUnit, matrix_eq_lem_334, aux_sym_324]

theorem aux_le_lem_2411 : aux_sym_6360 (aux_decl_49 P (n + 1) (n + 2)) ≤ aux_sym_6360 (P.E n) := by
  have ker : aux_decl_49 P (n + 1) (n + 2) ⊓ aux_sym_254 (aux_sym_10991 K (up 0)) (⊥ : M.Sub (aux_sym_87 n)) = ⊥ :=
    le_bot_iff.1 fun x hx => aux_sym_334.2 <| funext fun m => by
      by_cases hm : m.1 0 = 0
      · exact aux_eq_zero_lem_1391 P hx.1 hm
      · obtain ⟨m', rfl⟩ := aux_lem_18408 hm
        exact congrFun (aux_sym_334.1 (aux_iff_lem_777.1 hx.2)) m'
  rw [eq_of_matrix_lem_354 (aux_sym_10991 K (up 0 : aux_sym_87 n → _)), ker, aux_eq_zero_lem_1398, add_zero]
  refine aux_le_lem_1915 fun _ hy => ?_
  obtain ⟨x, hx, rfl⟩ := aux_iff_lem_1537.1 hy
  refine (aux_iff_lem_468 P).2 ⟨fun m => ?_, fun j a => mem_of_matrix_det_lem (det_ne_zero_of_zmod_lem j a) (eq_of_zmod_lem_247 j a)
    (((aux_iff_lem_468 P).1 hx.1).2 j a) fun _ => aux_eq_zero_lem_1391 P hx⟩
  have hm : m.1 0 < n + 1 := by have := aux_eq_lem_12824 1 m; simp only [Equiv.Perm.one_apply] at this; omega
  simpa [aux_eq_lem_6792, hm, ← sub_sub] using (aux_iff_lem_857 _ _).1 hx.2 (up 0 m)

def aux_sym_159 {k : ℕ} (D : AuxStruct29 M k) : AuxStruct29 M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa using D.det v
  aux_sym_6434 v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.aux_sym_6434 h
  z := D.z
  R := D.R
  int := D.int

variable [Infinite K]

def aux_sym_215 : AuxStruct29 M (zmodFinsetDef_31 p K).card := aux_sym_159 (detFinsetCardDef (zmodFinsetDef_31 p K) (zmodDef_95 p P.H) ((p + 1) * P.c.R))

theorem aux_eq_lem_8620 : (aux_sym_215 P).aux_sym_228.aux_sym_347 (1, 0) = aux_sym_7634 (zmodFinsetDef_31 p K) (zmodDef_95 p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  simpa [aux_sym_7634, aux_sym_283] using eq_of_matrix_det_lem_36 _ (aux_sym_215 P) !![1, 0; 0, -1] (by simp) (fun _ => rfl) rfl (1, 0)

theorem aux_eq_lem_10807 : (aux_sym_215 P).aux_sym_5734 = (p + 1) * ((p + 1) * P.c.R) := aux_eq_lem_9814 (zmodDef_95 p P.H) ((p + 1) * P.c.R)

theorem eq_of_card_lem_19 (v : Fin (zmodFinsetDef_31 p K).card) :
    ∃ j, ∃ c : K, matrixAlgHomZmodDef_5 K j 0 = c • (aux_sym_215 P).g v 0 ∧ (aux_sym_215 P).z v = P.H j := by
  obtain ⟨j, hg, hz⟩ := aux_lem_17329 (of_zmod_lem_148 P) v
  refine ⟨j, j.elim (-1) fun _ => 1, funext fun i => ?_, hz⟩
  rw [aux_sym_215, aux_sym_159]
  simp only [hg]
  cases j <;> fin_cases i <;> simp [matrixAlgHomZmodDef_5, aux_sym_439, aux_sym_138, Algebra.algebraMap_eq_smul_one]

theorem aux_mem_lem_1357 {i : ℕ} (hi : i ≤ n) {x : aux_sym_87 n → M.W} (hx : x ∈ (aux_decl_49 P n i).1) {π}
    (hπ : AuxNs244 P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (aux_sym_8248 (aux_sym_215 P) (auxDef_11928 P.c (P.c.R - i)) i (n - i + 1)).1 := by
  refine aux_mem_lem_1692 _ ((aux_iff_lem_857 _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, c, hg, hz⟩ := eq_of_card_lem_19 P v
  obtain ⟨y, -, rfl⟩ := ((aux_iff_lem_468 P).1 hx.1).2 j 0
  refine le_of_matrix_det_lem_4 ((aux_sym_215 P).det v) hg
    (fun r r' h => aux_sym_6440.anti _ (sub_le_sub_left (by exact_mod_cast Nat.add_le_add_left h i) _)) _
    ⟨fun r => π (y (slice (Equiv.swap 1 2) (Nat.sub_le n i) r)), (aux_iff_lem_857 _ _).2 fun r => ?_, ?_⟩
  · have e₀ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 0 = r := aux_eq_lem_8818 (Equiv.swap 1 2) _ r
    have e₁ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 1 = i :=
      (aux_eq_lem_1744 (Equiv.swap 1 2) _ r).trans (by omega)
    have := mem_of_zmod_lem_6 P (m := slice (Equiv.swap 1 2) (Nat.sub_le n i) r) (e₁.symm ▸ hx) (e₁.symm ▸ hπ)
    rwa [e₀, e₁, ← hz] at this
  · rw [AuxStruct26.eq_of_matrix_lem_516]
    exact funext fun r => congrArg π (congrFun ((of_zmod_lem_248 j).aux_eq_lem_8827 (Nat.sub_le n i) y).symm r)

theorem aux_le_lem_4033 {i : ℕ} (hi : i ≤ n) : aux_sym_6360 (aux_decl_49 P n i) ≤ aux_sym_6360 (aux_decl_49 P n (i + 1)) +
    aux_sym_6360 (aux_sym_8248 (aux_sym_215 P) (auxDef_11928 P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := aux_lem_20990 P.c (P.c.R - i)
  have e : ∀ r, (slice (finRotate 3) (Nat.sub_le n i) r).1 0 = i := fun r =>
    (aux_eq_lem_1744 (finRotate 3) _ r).trans (by omega)
  refine (le_of_matrix_lem_114 (aux_sym_10991 K (slice (finRotate 3) (Nat.sub_le n i)))
    (B := aux_sym_8248 (aux_sym_215 P) (auxDef_11928 P.c (P.c.R - i)) i (n - i + 1))
    (Z := aux_sym_3244 fun _ => P.c.z.step ((P.c.R - i : ℤ) + 1)) fun _ hy => ?_).trans
    (add_le_add (aux_le_lem_1915 fun x hx => ⟨hx.1.1, (aux_iff_lem_857 _ _).2 fun m => ?_⟩) le_rfl)
  · obtain ⟨x, hx, rfl⟩ := aux_iff_lem_1537.1 hy
    refine aux_iff_lem_4.2 ⟨_, aux_mem_lem_1357 P hi hx hπ, fun r => _ - π _, (aux_iff_lem_857 _ _).2 fun r => hπ.sub _ ?_,
      funext fun r => add_sub_cancel _ _⟩
    simpa [e] using (aux_iff_lem_857 _ _).1 hx.2 (slice (finRotate 3) (Nat.sub_le n i) r)
  · by_cases hm : m.1 0 = i
    · obtain ⟨r, rfl⟩ := aux_lem_31119 (finRotate 3) (Nat.sub_le n i) (m := m) (hm.trans (by omega))
      simpa [e] using (aux_iff_lem_857 _ _).1 (aux_iff_lem_777.1 hx.2) r
    · simpa only [Nat.lt_succ_iff_lt_or_eq, hm, or_false] using (aux_iff_lem_857 _ _).1 hx.1.2 m

theorem aux_lem_3719 :
    AuxNs2652 (aux_sym_7634 (zmodFinsetDef_31 p K) (zmodDef_95 p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  rw [← aux_eq_lem_8620, ← aux_eq_lem_10807]
  exact (aux_sym_215 P).aux_lem_3719 (by simp)

theorem card_le_lem_376 (i r : ℕ) :
    auxDef_11928 P.c (P.c.R - i) ⊓ ((aux_sym_215 P).aux_sym_228.aux_sym_347 (1, 0)).step ((aux_sym_215 P).aux_sym_5734 - ((zmodFinsetDef_31 p K).card * i + r : ℕ)) ≤
      P.aux_sym_318.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  rw [aux_eq_lem_10807, aux_eq_lem_8620, card_eq_lem_133]
  refine le_trans (inf_le_inf_left _ (aux_sym_6440.anti _ (le_of_eq ?_))) ((nnreal_le_lem_52 P.c (aux_lem_3719 P)
    (Fact.out : p.Prime).ne_zero _ ((p + 1) * ((p + 1) * P.c.R) - ((p + 1) * i + r))).trans (aux_sym_6440.anti _ (le_of_eq ?_)))
  all_goals push_cast; ring

theorem finset_sum_le_lem_30 (n : ℕ) : aux_sym_6360 (P.E n) ≤ aux_sym_6360 (aux_decl_49 P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), aux_sym_6360 (P.aux_sym_318.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  let Y : ℕ → ℕ → M.Sub Unit := fun i r =>
    auxDef_11928 P.c (P.c.R - i) ⊓ ((aux_sym_215 P).aux_sym_228.aux_sym_347 (1, 0)).step ((aux_sym_215 P).aux_sym_5734 - ((zmodFinsetDef_31 p K).card * i + r : ℕ))
  have h : ∀ N ≤ n + 1, aux_sym_6360 (P.E n) ≤ aux_sym_6360 (aux_decl_49 P n N) +
      ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range (n + 1 - i), aux_sym_6360 (Y i r) := fun N hN => by
    induction N with
    | zero => simpa using aux_le_lem_1915 (aux_le_lem_8658 P)
    | succ N ih =>
      rw [Finset.sum_range_succ, show n + 1 - N = n - N + 1 by omega]
      linarith [ih (by omega), aux_le_lem_4033 P (n := n) (i := N) (by omega),
        finset_sum_le_lem_81 (aux_sym_215 P) (auxDef_11928 P.c (P.c.R - N)) N (p := (1, 0)) (by simp) (n - N + 1)]
  refine (h _ le_rfl).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_range_diag_flip (n + 1) fun i r => aux_sym_6360 (Y i r)]
  refine Finset.sum_le_sum fun d _ => finset_sum_le_lem_139 P.c _ (fun i hi => ?_) fun _ => inf_le_left
  simpa only [show i + (d - i) = d by omega] using card_le_lem_376 P i (d - i)

end AuxNs5490
end aux_sym_4249.aux_sym_1256
