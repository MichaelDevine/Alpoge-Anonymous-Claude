import Proofs.Matrix.MatrixSubmoduleLinearMapDefs7
import Proofs.Matrix.MatrixSubringComplexMem
import Proofs.Matrix.MatrixTraceFinrankMem2
import Proofs.Matrix.MatrixSubmoduleEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs3549
open aux_sym_6671 Matrix aux_sym_6671.L Function AuxNs1203
open W (auxDef_194)
open aux_sym_10278 (aux_sym_3395 aux_sym_4509 AuxNs5727 aux_sym_8323)
open aux_sym_10665.P (aux_sym_4150 aux_sym_8370)
section
variable {S j n : ℕ} (b : aux_sym_6058 S) {K : Type} [Field K] {x y : K} {H D : AuxStruct54}
include b
theorem aux_sym_212 : AuxNs924.aux_sym_9569^[4] (A j S) ≤ A (j + 1) S := (AuxNs924.aux_le_lem_5047 (AuxNs4961.aux_sym_7269 b)).trans_eq AuxNs4961.aux_eq_lem_3028.symm
theorem aux_lem_31527 (h : aux_sym_1701 (A j S) x) (k : aux_sym_1701 (A j S) y) : aux_sym_1701 (A (j + 1) S) (x * y) := aux_lem_7231 (AuxNs924.aux_lem_24486 h k (AuxNs4961.aux_sym_2745 b (by norm_num))) (aux_sym_212 b)
theorem aux_lem_6765 (h : aux_sym_1701 (A j S) x) (k : aux_sym_1701 (A j S) y) : aux_sym_1701 (A (j + 1) S) (x + y) := aux_lem_7231 (AuxNs924.aux_lem_16060 h k (AuxNs4961.aux_sym_2745 b (by norm_num))) (aux_sym_212 b)
theorem aux_lem_13541 (h : aux_sym_1701 (A j S) x) (k : aux_sym_1701 (A j S) y) : aux_sym_1701 (A (j + 2) S) (x - y) := by
  have o : 1 ≤ A j S := AuxNs4961.aux_sym_2745 b (by norm_num)
  have := aux_lem_6765 b (aux_lem_7231 h (aux_le_lem_6523 j.le_succ S)) (aux_lem_31527 b (AuxNs924.aux_lem_17504 (c := -1) (by rw [abs_neg, abs_one]; exact_mod_cast o) o) k)
  rwa [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
theorem aux_lem_721 (l : n ≤ S) {f : Fin n → K} (h : ∀ i, aux_sym_1701 (A j S) (f i)) : aux_sym_1701 (A (j + 1) S) (∑ i, f i) :=
  aux_lem_7231 (AuxNs924.sum_mem_of_card_lem_2 ((Finset.card_fin n).trans_le (AuxNs4961.aux_sym_151 l)) fun i _ => h i) (aux_sym_212 b)
theorem of_matrix_lem_21 {σ τ : Type} {P : Matrix σ (Fin n) ℚ} {Q : Matrix (Fin n) τ ℚ} (l : n ≤ S) (h : AuxNs4330 (A j S) P) (k : AuxNs4330 (A j S) Q) :
    AuxNs4330 (A (j + 2) S) (P * Q) := fun i t => aux_lem_721 b l fun a => aux_lem_31527 b (h i a) (k a t)
theorem aux_lem_18745 {n' : ℕ} {P : Matrix (Fin n') (Fin n) ℚ} {v : aux_sym_3583 n ℝ} (l : n ≤ S) (h : AuxNs4330 S P) (s : ∀ i, aux_sym_1701 (A j S) (v i)) (i) :
    aux_sym_1701 (A (j + 2) S) ((aux_sym_4062 P *ᵥ v) i) := aux_lem_721 b l fun a => aux_lem_31527 b (aux_lem_7231 (K.AuxNs6209.aux_sym_2284 (Rat.castHom ℝ) (h i a)) (aux_le_lem_2368 j S)) (s a)
theorem aux_sym_7824 (s : aux_sym_270 D.L S) : AuxNs4330 (A 3 S) (aux_sym_9261 D.L ℚ) := fun i k => by
  have o : 1 ≤ S := le_trans (by norm_num) b
  show aux_sym_1701 _ (((D.L.c i * D.L.c k).trace : ℤ) : ℚ)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  exact aux_lem_721 b s.1 fun a => aux_lem_721 b s.1 fun t => aux_lem_31527 (j := 0) b (AuxNs924.aux_lem_17504 (s.2 ..) o) (AuxNs924.aux_lem_17504 (s.2 ..) o)
theorem aux_sym_5581 {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {q : ℚ} (aux_sym_4181 : aux_sym_270 H.L S) (h_step_31792 : aux_sym_270 D.L S) (s : auxDef_194 H) (h : AuxNs4330 (A 3 S) φ)
    (k : φᵀ * aux_sym_9261 D.L ℚ * φ = q • aux_sym_9261 H.L ℚ) (q0 : 0 ≤ q) {Z : ℕ} (l : A 8 S ≤ Z) :
    ∃ a : ℕ, (Z.factorial : ℝ) * q = a ∧ a ≤ Z.factorial * Z := by
  obtain ⟨i, t, n⟩ : ∃ i t, aux_sym_9261 H.L ℚ i t ≠ 0 := by
    by_contra! z
    have : NeZero H.n := ⟨(aux_sym_6529.aux_sym_7990.aux_sym_10535 s).ne'⟩
    exact det_ne_zero_lem_7 (R := ℚ) H.mem (by rw [show aux_sym_9261 H.L ℚ = 0 from Matrix.ext z, det_zero])
  have a := of_matrix_lem_21 b h_step_31792.1 (of_matrix_lem_21 b h_step_31792.1 (P := φᵀ) (fun i j => h j i) (aux_sym_7824 b h_step_31792)) (aux_sym_4876 h (aux_le_lem_6523 (by omega) S)) i t
  rw [k, Matrix.smul_apply, smul_eq_mul] at a
  have := aux_lem_31527 b a (K.AuxNs6209.aux_lem_4805 (aux_lem_7231 (aux_sym_7824 b aux_sym_4181 i t) (aux_le_lem_6523 (by omega) S)))
  rw [mul_inv_cancel_right₀ n] at this
  obtain ⟨d, u⟩ := (K.AuxNs366.aux_sym_1298 _ _ (K.AuxNs6209.aux_sym_2284 (Rat.castHom ℂ) this)).2.2.2.2.2.2 q rfl
  obtain ⟨c, hc⟩ := Nat.dvd_factorial q.den_pos (d.trans l)
  refine ⟨c * q.num.natAbs, ?_, Nat.mul_le_mul (Nat.le_of_dvd Z.factorial_pos (Dvd.intro_left _ hc.symm))
    ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le u)).trans l)⟩
  rw [hc, Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.2 q0), mul_comm (q.den : ℝ), mul_assoc]
  exact congrArg _ (by exact_mod_cast q.den_mul_eq_num)
end
variable {F : ℕ → ℕ} {D : AuxStruct54} {R : ℕ}
theorem aux_decl_456 (h : AuxNs6432 F) (s : aux_sym_2788 D R) : ∃ m E π ι, AuxNs399 (m := m) D E π ι ∧ ∀ j, aux_sym_270 (E j).L (F R) ∧ AuxNs4330 (F R) (π j) ∧ AuxNs4330 (F R) (ι j) := by
  obtain ⟨m, E, π, ι, a, p⟩ := h D R s
  have x := fun j => aux_sym_41 (a j).2.2.2.2.1 aux_sym_4150
  refine ⟨m, fun j => aux_sym_8370 (x j), π, ι, ⟨fun j => ⟨fun e => (a j).2.1.1 ?_, (a j).2.1.2⟩, fun j => ⟨(a j).2.2.2.2.1.1, fun y t =>
    (aux_sym_10665.P.aux_eq_lem_1843 (x j)).ge ((a j).2.2.2.2.1.2 y t)⟩, fun j => (a j).2.2.2.2.2.1, fun i j => (a j).2.2.2.2.2.2 i, fun y t =>
      (Finset.sum_congr rfl fun j _ => (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (aux_eq_lem_15563 (ι j) (π j)).symm)).trans (p y t),
        fun _ => rfl⟩, fun j => ⟨(a j).1.2.1, (a j).2.2.1, (a j).2.2.2.1⟩⟩
  obtain ⟨g, g', -, -, u, f⟩ := Z.aux_sym_4567.aux_eq_lem_9659 (x j)
  rw [← one_mulVec (E j).y₀, ← mul_eq_one_comm.1 u, ← mulVec_mulVec, f.trans e, mulVec_zero]
theorem aux_sym_90 {M w r Z : ℕ} {η : aux_sym_3583 D.n ℝ → Fin r → ℂ} (h : aux_sym_2962.AuxStruct50 M w η) (l : w ≤ Z) {ι : Type} [Finite ι] (v : ι → aux_sym_3583 D.n ℝ)
    (m : ∀ i, v i ∈ D.X) : ∃ g ∈ AuxNs1597 D (D.aux_sym_5807 M) Z.factorial, ∀ i, g (v i) ≠ 0 := by
  obtain ⟨⟨𝒯, a, -⟩, aux_sym_6643, f, -⟩ := h
  obtain ⟨t, ht⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun i => η (v i)) fun i => a.model.ne _ (m i)
  obtain ⟨e, he⟩ := Nat.dvd_factorial aux_sym_6643 l
  have s : (∑ i, (t fun j => if i = j then 1 else 0) • fun y => η y i) ∈ AuxNs1597 D (D.aux_sym_5807 M) w :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (f i)
  refine ⟨_ ^ e, ⟨pow_mem (S := aux_sym_10665.P.aux_sym_10006 D) s.1 e, fun γ c y u => by
    rw [Pi.pow_apply, Pi.pow_apply, s.2 γ c y u, mul_pow, ← pow_mul, he]⟩, fun i => pow_ne_zero e fun z => ht i (Eq.trans ?_ z)⟩
  rw [LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem aux_lem_10409 (cn : aux_sym_10665.auxDef_10560) (aux_sym_6806 : aux_sym_8323) (aux_sym_9570 : aux_sym_6529.auxDef_4023) (g : AuxStruct114 F) : auxDef_1701 F := fun de aux_sym_4565 hs D D' α z M R s s' lv sq az p => by
  obtain ⟨m, E, π, ι, c, e⟩ := aux_decl_456 de s
  have h : aux_sym_3730 D D' (aux_sym_4062 α) z := ⟨aux_sym_8426.aux_eq_lem_124 p.lie, p.aux_sym_5619.1, p.mem⟩
  have r := aux_sym_10656 g R
  have b : aux_sym_6058 (F R) := le_trans s.1 r
  have r1 := aux_le_lem_2368 9 (F R)
  have r2 : F (A 9 (F R)) ≤ F (F (F R)) := g.mono (g.le _)
  have aux_sym_1252 := (aux_sym_10656 g _).trans r2
  have aux_sym_4206 := s.2.1.1.trans r
  have aux_sym_3129 : ∀ i, aux_sym_1701 (A 0 (F R)) (D.y₀ i) := fun i => aux_lem_7231 (s.2.2 (i, ())) r
  have aux_sym_2778 := fun j => aux_lem_18745 b aux_sym_4206 (e j).2.1 aux_sym_3129
  have aux_sym_4639 : ∀ j, aux_sym_2788 (E j) (A 9 (F R)) := fun j => ⟨AuxNs4961.aux_sym_7269 b, ⟨(e j).1.1.trans r1, fun i k t => ((e j).1.2 i k t).trans (Nat.cast_le.2 r1)⟩,
    fun i => by rw [c.b j]; exact aux_lem_7231 (aux_sym_2778 j i.1) (aux_le_lem_6523 (by omega) _)⟩
  have h_step_47868 := fun j => of_matrix_lem_21 (j := 0) b aux_sym_4206 (aux_sym_4876 sq r) (e j).2.2
  choose q aux_sym_5119 using fun j => aux_sym_8426.aux_lem_18108 (E j) D' _ (c.s j) (aux_decl_27 c p.lie j)
  choose a aux_sym_1303 al using fun j => aux_sym_5581 b (e j).1 (aux_sym_9924 s' r).2.1 (c.s j) (aux_sym_4876 (h_step_47868 j) (aux_le_lem_6523 (by omega) _)) (aux_sym_5119 j) (aux_sym_4426 c h p.lie (aux_sym_5119 j))
    ((aux_le_lem_6523 (by omega) _).trans aux_sym_1252)
  choose Γ l1 aux_sym_1247 using fun j => aux_sym_4565 (E j) D' _ (aux_sym_5955 π ι α z j D.y₀) M _ (aux_sym_4639 j) (aux_sym_9924 s' (r.trans r1)) (c.s j) (aux_lem_32283 lv (r.trans r1))
    (aux_sym_4876 (h_step_47868 j) (aux_le_lem_6523 (by omega) _)) (fun i => aux_lem_6765 b (aux_lem_18745 b aux_sym_4206 (aux_sym_4876 sq r) (fun t => aux_lem_13541 b (aux_lem_7231 (aux_sym_3129 t) (aux_le_lem_6523 (by omega) _))
      (aux_lem_18745 b (e j).1.1 (e j).2.2 (aux_sym_2778 j) t)) i.1) (aux_lem_7231 (az i) (r.trans (aux_le_lem_2368 8 _)))) (aux_decl_27 c p.lie j) (aux_sym_10075 c h j _) (aux_sym_4469 c h aux_sym_4150 _ aux_sym_4150)
  have n' := s'.2.1.1.trans (r.trans (r1.trans aux_sym_1252))
  have h_step_54634 := aux_sym_4206.trans (r1.trans aux_sym_1252)
  have aux_sym_9054 := fun j => aux_sym_204 (S := aux_sym_6157 (π j)) (fun β i => c.aux_sym_9054 (fun j => aux_lem_969 (aux_sym_4876 (e j).2.1 (r1.trans aux_sym_1252)))
    (fun j => aux_lem_969 (aux_sym_4876 (e j).2.2 (r1.trans aux_sym_1252))) dvd_rfl i j) (l1 j).2.1.ne'
  have aux_sym_4243 : ∀ j, ∃ w r η, w ≤ F (F (F R)) ∧ aux_sym_2962.AuxStruct50 (D := E j) 3 w (r := r) η := fun j =>
    let ⟨w, r, η, _, u, v, _⟩ := hs _ _ (aux_sym_4639 j) _ le_rfl 3 1 ⟨three_pos, dvd_rfl, AuxNs4961.aux_sym_2745 b (by norm_num)⟩ one_pos (AuxNs4961.aux_sym_2745 b (by norm_num))
    ⟨w, r, η, (le_self_add.trans u).trans r2, v.1⟩
  have o : ∀ {x}, x ≤ A 5 (F (F (F R))) → x ≤ aux_sym_8270 F R := fun t => aux_le_lem_10467 g t
  replace b : aux_sym_6058 (F (F (F R))) := le_trans b (r1.trans aux_sym_1252)
  generalize F (F (F R)) = Z at r2 aux_sym_1303 al n' h_step_54634 aux_sym_9054 aux_sym_4243 o b
  have f1 := AuxNs4961.aux_sym_3081 b (j := 0) (le_refl Z)
  have u : ∀ {x i j}, x ≤ A i Z → i ≤ j → x ≤ A j Z := fun t l => t.trans (aux_le_lem_6523 l Z)
  refine ⟨(⨅ j, aux_decl_11 (aux_sym_6157 (π j)) (D.aux_sym_5807 (3 * (Z.factorial * Z.factorial))) (Γ j)) ⊓ D.aux_sym_5807 (3 * (Z.factorial * Z.factorial)),
    Z.factorial * Z.factorial * Z.factorial, Z.factorial * Z * Z.factorial * Z.factorial, aux_lem_5725 (aux_lem_27154 (Y := Z ^ m) inf_le_right ?_
      (by positivity) (dvd_mul_right _ _)) (o (AuxNs4961.aux_sym_255 b (u (AuxNs4961.aux_sym_9569 b (j := 0) (le_refl Z) (c.aux_sym_2600.trans h_step_54634)) (by omega))
        (AuxNs4961.aux_sym_9569 b (AuxNs4961.aux_sym_255 b (AuxNs4961.aux_sym_2745 b (by norm_num)) (AuxNs4961.aux_sym_255 b f1 f1)) (u (AuxNs4961.aux_sym_9569 b (j := 0) h_step_54634 (AuxNs4961.aux_sym_2745 b (by norm_num))) (by omega))))),
    by positivity, o (AuxNs4961.ad b (u (AuxNs4961.aux_sym_255 b (AuxNs4961.aux_sym_255 b f1 f1) (u f1 (by omega))) (by omega))
      (AuxNs4961.aux_sym_255 b (AuxNs4961.aux_sym_255 b (AuxNs4961.aux_sym_255 b f1 (aux_le_lem_2368 1 Z)) (u f1 (by omega))) (u f1 (by omega)))), fun Ξ t => aux_sym_216 c h p.lie cn aux_sym_6806 aux_sym_9570 lv.2.1 aux_sym_5119 aux_sym_1303 n'
        (fun j => Nat.mul_le_mul_right _ (al j)) (fun β i => ?_) t fun j => ?_⟩
  · rw [Subgroup.inf_relIndex_right]
    exact ⟨Subgroup.relIndex_iInf_ne_zero fun j => (aux_sym_9054 j).1, (Subgroup.relIndex_iInf_le _).trans ((Finset.prod_le_pow_card _ _ _
      fun j _ => (aux_sym_9054 j).2.trans ((l1 j).2.2.trans r2)).trans_eq (by rw [Finset.card_fin]))⟩
  · refine ⟨la (Subgroup.mem_inf.1 i).2, fun j => ?_⟩
    obtain ⟨-, δ, d, k⟩ := aux_sym_1259.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 i).1 j)
    exact ⟨δ, (l1 j).1 d, k, aux_sym_1247 j δ d⟩
  · obtain ⟨w, r, η, v, k⟩ := aux_sym_4243 j
    obtain ⟨f, x, y⟩ := aux_sym_90 k v (fun i : Ξ => aux_sym_4062 (π j) *ᵥ i.1) fun i => aux_sym_41 (c.h j) (t i.2)
    exact ⟨f, x, fun i m => y ⟨i, m⟩⟩
end aux_sym_4729.aux_sym_6445.AuxNs3549
