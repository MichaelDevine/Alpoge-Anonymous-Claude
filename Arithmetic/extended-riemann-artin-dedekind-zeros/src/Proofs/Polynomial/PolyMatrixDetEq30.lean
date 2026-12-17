module
public import Proofs.Matrix.MatrixDetSubmodule32
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq63

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs5490
open aux_sym_10033 aux_sym_10033.AuxNs5490 AuxStruct26.Sub aux_sym_3844 AuxNs2070
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem card_eq_lem_133 : (zmodFinsetDef_31 p K).card = p + 1 := by
  simp [zmodFinsetDef_31]
  exact (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
theorem aux_eq_lem_9814 (z : OnePoint K → M.F) (R : ℕ) : (detFinsetCardDef (zmodFinsetDef_31 p K) z R).aux_sym_5734 = (p + 1) * R := by
  simp [AuxStruct29.aux_sym_5734, detFinsetCardDef, card_eq_lem_133]

theorem aux_lem_17329 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, AuxNs2652 (y t) R) (v : Fin (zmodFinsetDef_31 p K).card) :
    ∃ t, (detFinsetCardDef (zmodFinsetDef_31 p K) (zmodDef_95 p y) R).g v = aux_sym_439 (aux_sym_138 p t) ∧
      (detFinsetCardDef (zmodFinsetDef_31 p K) (zmodDef_95 p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((zmodFinsetDef_31 p K).equivFin.symm v).2
  refine ⟨t, by rw [ht]; rfl, ?_⟩
  show aux_decl_664 R (y (Function.invFun (aux_sym_138 p) _)) = y t
  rw [← ht, Function.leftInverse_invFun (aux_sym_138 p).injective t, (hy t).aux_decl_664]

variable (K) in
def matrixAlgHomZmodDef_5 (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def aux_sym_4519 (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem det_ne_zero_of_zmod_lem_7 (j : OnePoint (ZMod p)) : (matrixAlgHomZmodDef_5 K j).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [matrixAlgHomZmodDef_5, Matrix.det_fin_two]
theorem det_ne_zero_of_zmod_lem (j : OnePoint (ZMod p)) (a : ZMod p) : (zmodDef_184 (K := K) p j a).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [zmodDef_184, Matrix.det_fin_three]
theorem eq_of_zmod_lem_247 (j : OnePoint (ZMod p)) (a : ZMod p) : zmodDef_184 (K := K) p j a 1 = Pi.single 0 1 := by
  induction j using OnePoint.rec <;> funext i <;> fin_cases i <;> simp [zmodDef_184]
theorem alg_hom_eq_of_zmod_lem (j : OnePoint (ZMod p)) (a : ZMod p) :
    zmodDef_184 (K := K) p j a = aux_sym_4519 (algebraMap _ K a) * zmodDef_184 p j 0 := by
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [zmodDef_184, aux_sym_4519, Matrix.mul_apply, Fin.sum_univ_three]
theorem of_zmod_lem_248 (j : OnePoint (ZMod p)) :
    AuxNs581 (zmodDef_184 (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (matrixAlgHomZmodDef_5 K j) := by
  unfold AuxNs581
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [zmodDef_184, matrixAlgHomZmodDef_5, finRotate_apply, Equiv.swap_apply_of_ne_of_ne]
theorem aux_lem_18722 (a : K) : AuxNs581 (aux_sym_4519 a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  unfold AuxNs581
  ext i k; fin_cases i <;> fin_cases k <;> simp [aux_sym_4519, Equiv.swap_apply_of_ne_of_ne]
theorem eq_of_matrix_det_lem_37 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : aux_sym_87 n → M.W) :
    aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 g⁻¹ n) (aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 g n) y) = y := by
  rw [aux_sym_2966, ← eq_of_matrix_lem_70, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), matrix_eq_lem_334,
      aux_sym_324]
private theorem sum_mem_lem {S : M.Sub Unit} {e : ℕ} (c : Fin e → K) {w : Fin e → M.W}
    (h : ∀ r, (fun _ => w r) ∈ S.1) : (fun _ => ∑ r, c r • w r) ∈ S.1 := by
  convert S.1.sum_mem (t := Finset.univ) fun r _ => S.1.smul_mem (c r) (h r) using 1
  funext; simp [Finset.sum_apply]
private theorem aux_mem_lem_1749 {e : ℕ} {X : Fin e → M.Sub Unit} {w : Fin e → M.W} (hw : w ∈ (aux_sym_3244 X).1) :
    aux_sym_47 M.W (matrixDef_277 !![-1, 0; 0, (1 : K)] e) w ∈ (aux_sym_3244 X).1 := by
  rw [aux_iff_lem_857] at hw ⊢
  intro i
  rw [aux_sym_9294, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
  · exact (X i).1.smul_mem _ (hw i)
  · have h0 : polyMatrixDef_9 !![-1, 0; 0, (1 : K)] 0 = Polynomial.C (-1) * Polynomial.X := by simp [polyMatrixDef_9]
    have h1 : polyMatrixDef_9 !![-1, 0; 0, (1 : K)] 1 = 1 := by simp [polyMatrixDef_9]
    rw [show matrixDef_277 !![-1, 0; 0, (1 : K)] e i k = 0 by
      simp only [matrixDef_277, h0, h1, one_pow, mul_one, mul_pow, ← Polynomial.C_pow,
          Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.2 fun h => absurd (Fin.ext h).symm hk, zero_smul]

variable (P : AuxNs1909 p M) {n : ℕ}
theorem aux_iff_lem_468 {x : aux_sym_87 n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : aux_sym_87 n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (matrixDef_254 (zmodDef_184 p j a) (P.z j a) P.c.R n).1 := by
  simp only [AuxNs1909.E, AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, aux_sym_10033.AuxNs777.i_inf_iff_lem]
  rw [matrixDef_254, matrix_eq_lem_334, AuxStruct26.Sub.aux_lem_78, aux_iff_lem_857]
def aux_decl_49 (n i : ℕ) : M.Sub (aux_sym_87 n) :=
  P.E n ⊓ aux_sym_3244 fun m : aux_sym_87 n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)
theorem lt_of_zmod_lem_16 {i : ℕ} {j : OnePoint (ZMod p)} {y : aux_sym_87 n → M.W}
    (hy : aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 (zmodDef_184 (K := K) p j 0) n) y ∈ (aux_decl_49 P n i).1) (m : aux_sym_87 n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using aux_eq_lem_2432 m
  obtain ⟨d, hd, h_step_23904⟩ : ∃ d, d ≤ n ∧ m.1 1 = n - d := ⟨n - m.1 1, Nat.sub_le _ _, by omega⟩
  obtain ⟨r, rfl⟩ := aux_lem_31119 (Equiv.swap 1 2) hd (m := m) (by simpa using h_step_23904)
  have e2 : y ∘ slice (Equiv.swap 1 2) hd = aux_sym_47 M.W (matrixDef_277 (matrixAlgHomZmodDef_5 K j)⁻¹ (d + 1))
      (aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 (zmodDef_184 (K := K) p j 0) n) y ∘ slice (finRotate 3) hd) := by
    rw [(of_zmod_lem_248 j).aux_eq_lem_8827 hd y, aux_sym_2966, ← eq_of_matrix_lem_552,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_zmod_lem_7 j)), matrix_eq_lem_212,
      aux_sym_324]
  have hx := (aux_iff_lem_857 _ _).1 (Submodule.mem_inf.1 hy).2
  rw [show y (slice _ hd r) = _ from congrFun e2 r, aux_sym_9294, h_step_23904]
  refine sum_mem_lem _ fun r' => ?_
  have h0 : (slice (finRotate 3) hd r').1 0 = n - d := by
    simpa [finRotate_apply] using aux_eq_lem_1744 (finRotate 3) hd r'
  simpa [h0] using hx (slice (finRotate 3) hd r')
abbrev star (j : OnePoint (ZMod p)) : AuxStruct29 M (zmodFinsetDef_31 p K).card := detFinsetCardDef (zmodFinsetDef_31 p K) (zmodDef_238 P.c.z P.z j) P.c.R
theorem mem_of_zmod_lem_15 {j : OnePoint (ZMod p)} {y : aux_sym_87 n → M.W}
    (hy : aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 (zmodDef_184 (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    aux_sym_47 M.W (matrixDef_277 (aux_sym_439 (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).aux_decl_973 (d + 1)).1 := by
  refine aux_sym_10033.AuxNs777.i_inf_iff_lem.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ : ∃ t, (star P j).g v = aux_sym_439 (aux_sym_138 p t) ∧ (star P j).z v = t.elim P.c.z (P.z j) :=
    aux_lem_17329 (fun t => by induction t using OnePoint.rec; exacts [P.c.int, P.int j _]) v
  change _ ∈ ((aux_sym_3244 fun i : Fin (d + 1) => ((star P j).z v).step (P.c.R - (i : ℕ))).map
    (matrixDef_277 ((star P j).g v) (d + 1))).1
  rw [hg, hz]
  induction t using OnePoint.rec
  · refine ⟨_, (aux_iff_lem_857 _ _).2 fun r => ?_, rfl⟩
    have h1 : (slice (Equiv.swap (0 : Fin 3) 1) hd r).1 1 = r := by
      simpa using aux_eq_lem_8818 (Equiv.swap (0 : Fin 3) 1) hd r
    have hc : aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 (zmodDef_184 (K := K) p j 0) n) y ∈ (aux_decl_49 P n 0).1 :=
      Submodule.mem_inf.2 ⟨hy, (aux_iff_lem_857 _ _).2 fun m => by simpa using ((aux_iff_lem_468 P).1 hy).1 m⟩
    simpa [h1] using lt_of_zmod_lem_16 P hc (slice (Equiv.swap 0 1) hd r)
  · rename_i s
    obtain ⟨w, hw, hwy⟩ := ((aux_iff_lem_468 P).1 hy).2 j s
    rw [alg_hom_eq_of_zmod_lem, eq_of_matrix_lem_70, aux_sym_10662] at hwy
    have hy' : aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 (aux_sym_4519 (algebraMap _ K s)) n) w = y := by
      simpa [eq_of_matrix_det_lem_37 (det_ne_zero_of_zmod_lem j 0)] using congrArg (aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 (zmodDef_184 (K := K) p j 0)⁻¹ n)) hwy
    have hB : !![algebraMap (ZMod p) K s, 1; 1, 0] * aux_sym_439 OnePoint.infty =
        !![-1, 0; 0, 1] * aux_sym_439 (aux_sym_138 p (s : OnePoint (ZMod p))) := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [aux_sym_439, aux_sym_138, Algebra.algebraMap_eq_smul_one]
    rw [← hy', (aux_lem_18722 _).aux_eq_lem_8827 hd w, aux_sym_2966, ← eq_of_matrix_lem_552, hB, eq_of_matrix_lem_552, ← aux_sym_2966]
    refine ⟨_, aux_mem_lem_1749 ((aux_iff_lem_857 _ _).2 fun r => ?_), rfl⟩
    have h0 : (slice (1 : Equiv.Perm (Fin 3)) hd r).1 0 = r := by
      simpa using aux_eq_lem_8818 (1 : Equiv.Perm (Fin 3)) hd r
    simpa [h0] using (aux_iff_lem_857 _ _).1 hw (slice 1 hd r)

variable [Infinite K]
theorem eq_of_zmod_lem_253 (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).aux_sym_7152 ((star P j).aux_sym_204 a)).auxDef_6872 (aux_sym_439 OnePoint.infty) P.c :=
  AuxNs639.aux_sym_1662 (AuxStruct209.of_matrix_det_lem_40 _ (by simp [det_eq_lem_43]) _) a
theorem of_zmod_lem_148 (j : OnePoint (ZMod p)) : AuxNs2652 (P.H j) ((p + 1) * P.c.R) := by
  have hR := aux_eq_lem_9814 (K := K) (p := p) (zmodDef_238 P.c.z P.z j) P.c.R
  have hinf : (aux_sym_439 (K := K) OnePoint.infty).det ≠ 0 := by simp [det_eq_lem_43]
  generalize (p + 1) * P.c.R = N at hR ⊢
  refine ⟨fun a => by simp only [eq_of_zmod_lem_253, AuxStruct29.aux_sym_204, Int.ceil_intCast], ?_, ?_⟩ <;> rw [eq_of_zmod_lem_253]
  · refine top_unique ?_
    calc ⊤ = (AuxNs4727.const ⊤).auxDef_6872 (aux_sym_439 OnePoint.infty) P.c := by rw [AuxNs4727.aux_lem_15493 hinf,
        AuxNs66.aux_eq_lem_10261]
      _ ≤ _ := AuxNs4727.aux_le_lem_9353 (c := P.c) (AuxNs4727.aux_iff_lem_16.2 fun e => le_top.trans_eq (AuxStruct29.aux_eq_lem_7189 _ ?_ e).symm)
    simp only [AuxStruct29.aux_sym_204, hR, Int.ceil_neg, Int.floor_natCast]
    omega
  · refine bot_unique ?_
    calc _ ≤ (AuxNs4727.const ⊥).auxDef_6872 (aux_sym_439 OnePoint.infty) P.c := AuxNs4727.aux_le_lem_9353 (c := P.c) (AuxNs4727.aux_iff_lem_16.2 fun e => ?_)
      _ = ⊥ := by rw [AuxNs4727.aux_lem_15493 hinf, AuxNs66.aux_eq_lem_1035]
    have h0 : (star P j).aux_sym_204 (N + 1) = 0 := by
      simp [AuxStruct29.aux_sym_204, hR]
    rw [h0]
    exact (AuxStruct29.aux_eq_lem_9561 _ e).trans_le bot_le
theorem mem_of_zmod_lem_6 {j : OnePoint (ZMod p)} {y : aux_sym_87 n → M.W} {m : aux_sym_87 n}
    (hy : aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 (zmodDef_184 (K := K) p j 0) n) y ∈ (aux_decl_49 P n (m.1 1)).1) {π}
    (hπ : AuxNs244 P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using aux_eq_lem_2432 m
  have hm : m.1 0 + m.1 1 ≤ n := by omega
  obtain ⟨r, hr⟩ := aux_lem_31119 (Equiv.swap 0 1) hm (m := m) (by simp [Equiv.swap_apply_of_ne_of_ne]; omega)
  have hz : ∀ i', (slice (Equiv.swap (0 : Fin 3) 1) hm i').1 1 = i' := fun i' => by
    simpa using aux_eq_lem_8818 (Equiv.swap (0 : Fin 3) 1) hm i'
  have hr1 : (r : ℕ) = m.1 1 := by rw [← hz r, hr]
  have hR := aux_eq_lem_9814 (K := K) (p := p) (zmodDef_238 P.c.z P.z j) P.c.R
  have hidx : (star P j).aux_sym_204 (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 0 + m.1 1 + 1 := by
    generalize (p + 1) * P.c.R = N at hR ⊢
    simp only [AuxStruct29.aux_sym_204, hR, Int.ceil_sub_natCast, Int.ceil_natCast]
    omega
  have key := AuxNs244.mem_of_matrix_det_lem_7 P.c (𝔟 := (star P j).aux_sym_7152 (m.1 0 + m.1 1 + 1))
    (by simp [det_eq_lem_43]) (κ := y ∘ slice (Equiv.swap 0 1) hm) (i := r)
    (AuxStruct29.aux_le_lem_2179 _ le_rfl (mem_of_zmod_lem_15 P (Submodule.mem_inf.1 hy).1 hm))
    (fun i' => by simpa [hz,
        hr1] using lt_of_zmod_lem_16 P hy (slice (Equiv.swap 0 1) hm i')) (by rwa [hr1])
  rw [eq_of_zmod_lem_253, hidx]
  simpa [hr] using key

end AuxNs5490
end aux_sym_4249.aux_sym_1256
