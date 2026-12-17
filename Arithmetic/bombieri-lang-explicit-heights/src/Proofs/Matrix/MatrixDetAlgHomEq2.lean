module

public import Proofs.Matrix.MatrixDetSubmodule12
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq6

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs5490
open aux_sym_10033 aux_sym_10033.AuxNs5490 AuxStruct26.Sub aux_sym_3844 AuxNs2070
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem card_eq_lem_133 : (zmodFinsetDef_31 p K).card = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [zmodFinsetDef_31, Finset.card_map, Finset.card_univ, this, Fintype.card_option, ZMod.card]

theorem aux_eq_lem_9814 (z : OnePoint K → M.F) (R : ℕ) : (detFinsetCardDef (zmodFinsetDef_31 p K) z R).aux_sym_5734 = (p + 1) * R := by
  simp [AuxStruct29.aux_sym_5734, detFinsetCardDef, card_eq_lem_133]

theorem aux_lem_17329 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, AuxNs2652 (y t) R) (v : Fin (zmodFinsetDef_31 p K).card) :
    ∃ t, (detFinsetCardDef (zmodFinsetDef_31 p K) (zmodDef_95 p y) R).g v = aux_sym_439 (aux_sym_138 p t) ∧
      (detFinsetCardDef (zmodFinsetDef_31 p K) (zmodDef_95 p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((zmodFinsetDef_31 p K).equivFin.symm v).2
  refine ⟨t, congrArg aux_sym_439 ht.symm, ?_⟩
  change aux_decl_664 R (y (Function.invFun (aux_sym_138 p) ((zmodFinsetDef_31 p K).equivFin.symm v).1)) = _
  rw [← ht, Function.leftInverse_invFun (aux_sym_138 p).injective, (hy t).aux_decl_664]

variable (K) in
def matrixAlgHomZmodDef_5 (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def aux_sym_4519 (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem det_ne_zero_of_zmod_lem_7 (j : OnePoint (ZMod p)) : (matrixAlgHomZmodDef_5 K j).det ≠ 0 := by
  cases j <;> simp [matrixAlgHomZmodDef_5]

theorem det_ne_zero_of_zmod_lem (j : OnePoint (ZMod p)) (a : ZMod p) : (zmodDef_184 (K := K) p j a).det ≠ 0 := by
  cases j <;> simp [zmodDef_184, Matrix.det_fin_three]

theorem eq_of_zmod_lem_247 (j : OnePoint (ZMod p)) (a : ZMod p) : zmodDef_184 (K := K) p j a 1 = Pi.single 0 1 := by
  funext i
  cases j <;> fin_cases i <;> simp [zmodDef_184]

theorem alg_hom_eq_of_zmod_lem (j : OnePoint (ZMod p)) (a : ZMod p) :
    zmodDef_184 (K := K) p j a = aux_sym_4519 (algebraMap _ K a) * zmodDef_184 p j 0 := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [zmodDef_184, aux_sym_4519, Matrix.mul_apply, Fin.sum_univ_three]

theorem of_zmod_lem_248 (j : OnePoint (ZMod p)) :
    AuxNs581 (zmodDef_184 (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (matrixAlgHomZmodDef_5 K j) := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [zmodDef_184, matrixAlgHomZmodDef_5, Equiv.swap_apply_def]

theorem aux_lem_18722 (a : K) : AuxNs581 (aux_sym_4519 a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  ext r i
  fin_cases r <;> fin_cases i <;> simp [aux_sym_4519, Equiv.swap_apply_def]

theorem eq_of_matrix_det_lem_37 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : aux_sym_87 n → M.W) :
    aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 g⁻¹ n) (aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 g n) y) = y := by
  rw [aux_sym_2966, ← eq_of_matrix_lem_70, Matrix.mul_nonsing_inv g hg.isUnit, matrix_eq_lem_334, aux_sym_324]

variable (P : AuxNs1909 p M) {n : ℕ}

theorem aux_iff_lem_468 {x : aux_sym_87 n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : aux_sym_87 n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (matrixDef_254 (zmodDef_184 p j a) (P.z j a) P.c.R n).1 := by
  rw [AuxNs1909.E, aux_iff_lem_49, matrixDef_254, matrix_eq_lem_334, AuxStruct26.Sub.aux_lem_78, aux_iff_lem_857]
  simp only [AuxNs777.i_inf_iff_lem]

def aux_decl_49 (n i : ℕ) : M.Sub (aux_sym_87 n) :=
  P.E n ⊓ aux_sym_3244 fun m : aux_sym_87 n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)

theorem lt_of_zmod_lem_16 {i : ℕ} {j : OnePoint (ZMod p)} {y : aux_sym_87 n → M.W}
    (hy : aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 (zmodDef_184 (K := K) p j 0) n) y ∈ (aux_decl_49 P n i).1) (m : aux_sym_87 n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hm : m.1 1 ≤ n := by have := aux_eq_lem_12824 1 m; simp at this; omega
  have hd : n - m.1 1 ≤ n := Nat.sub_le ..
  obtain ⟨r, hr⟩ := aux_lem_31119 (Equiv.swap 1 2) hd (m := m) (by simp; omega)
  have : y ∘ slice (Equiv.swap 1 2) hd ∈
      (aux_sym_3244 fun _ => P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
    refine mem_of_matrix_det_lem_4 (det_ne_zero_of_matrix_lem_22 (det_ne_zero_of_zmod_lem_7 j) _) ?_
    rw [← (of_zmod_lem_248 j).aux_eq_lem_8827 hd]
    refine (aux_iff_lem_857 _ _).2 fun r => ?_
    have e : (slice (finRotate 3) hd r).1 0 = m.1 1 := (aux_eq_lem_1744 (finRotate 3) hd r).trans (by omega)
    simpa only [e, Function.comp_apply] using (aux_iff_lem_857 _ _).1 hy.2 (slice (finRotate 3) hd r)
  simpa only [Function.comp_apply, hr] using (aux_iff_lem_857 _ _).1 this r

abbrev star (j : OnePoint (ZMod p)) : AuxStruct29 M (zmodFinsetDef_31 p K).card := detFinsetCardDef (zmodFinsetDef_31 p K) (zmodDef_238 P.c.z P.z j) P.c.R

theorem mem_of_zmod_lem_15 {j : OnePoint (ZMod p)} {y : aux_sym_87 n → M.W}
    (hy : aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 (zmodDef_184 (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    aux_sym_47 M.W (matrixDef_277 (aux_sym_439 (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).aux_decl_973 (d + 1)).1 := by
  refine AuxNs777.i_inf_iff_lem.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ := aux_lem_17329 (y := fun t => t.elim P.c.z (P.z j)) (R := P.c.R)
    (fun t => by cases t; exacts [P.c.int, P.int j _]) v
  change _ ∈ (AuxNs231.aux_sym_140 ((star P j).g v) (fun r => ((star P j).z v).step (P.c.R - r)) (d + 1)).1
  rw [show (star P j).g v = _ from hg, show (star P j).z v = _ from hz]
  cases t with
  | infty =>
    refine ⟨_, (aux_iff_lem_857 _ _).2 fun r => ?_, rfl⟩
    have hy' : aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 (zmodDef_184 (K := K) p j 0) n) y ∈ (aux_decl_49 P n 0).1 :=
      ⟨hy, (aux_iff_lem_857 _ _).2 fun m => by simpa using ((aux_iff_lem_468 P).1 hy).1 m⟩
    have e : (slice (Equiv.swap 0 1) hd r).1 1 = r := aux_eq_lem_8818 (Equiv.swap 0 1) hd r
    simpa [e] using lt_of_zmod_lem_16 P hy' (slice (Equiv.swap 0 1) hd r)
  | coe a =>
    obtain ⟨y', hy', e⟩ := ((aux_iff_lem_468 P).1 hy).2 j a
    rw [alg_hom_eq_of_zmod_lem, eq_of_matrix_lem_70, aux_sym_10662] at e
    obtain rfl : aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 (aux_sym_4519 (algebraMap _ K a)) n) y' = y := by
      rw [← eq_of_matrix_det_lem_37 (det_ne_zero_of_zmod_lem j 0) y, ← e, eq_of_matrix_det_lem_37 (det_ne_zero_of_zmod_lem j 0)]
    rw [(aux_lem_18722 _).aux_eq_lem_8827 hd, aux_sym_2966, ← eq_of_matrix_lem_552]
    refine le_of_matrix_det_lem_4 (c := -1) (by rw [det_eq_lem_43]; exact one_ne_zero) ?_
      (fun r r' h => aux_sym_6440.anti _ (sub_le_sub_left (by exact_mod_cast h) _)) _ ⟨_, (aux_iff_lem_857 _ _).2 fun r => ?_, rfl⟩
    · funext i
      fin_cases i <;> simp [aux_sym_439, aux_sym_138, Matrix.mul_apply, Fin.sum_univ_two]
    · have e : (slice 1 hd r).1 0 = r := aux_eq_lem_8818 1 hd r
      simpa [e] using (aux_iff_lem_857 _ _).1 hy' (slice 1 hd r)

variable [Infinite K]

theorem eq_of_zmod_lem_253 (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).aux_sym_7152 ((star P j).aux_sym_204 a)).auxDef_6872 (aux_sym_439 OnePoint.infty) P.c := rfl

theorem of_zmod_lem_148 (j : OnePoint (ZMod p)) : AuxNs2652 (P.H j) ((p + 1) * P.c.R) := by
  have hg : (aux_sym_439 (K := K) OnePoint.infty).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  rw [← aux_eq_lem_9814 (K := K) (zmodDef_238 P.c.z P.z j)]
  refine ⟨fun a => by simp only [eq_of_zmod_lem_253, AuxStruct29.aux_sym_204, Int.ceil_intCast], ?_, ?_⟩
  · have : (star P j).aux_sym_7152 ((star P j).aux_sym_204 (-(star P j).aux_sym_5734)) = AuxNs4727.const ⊤ := AuxNs4727.ext (funext fun e =>
      (AuxStruct29.aux_eq_lem_7189 _ (by rw [AuxStruct29.aux_sym_204, Int.ceil_neg, Int.floor_natCast]; omega) e).trans (AuxNs4727.aux_eq_lem_15885 e).symm)
    rw [eq_of_zmod_lem_253, this, AuxNs4727.aux_lem_15493 hg, AuxNs66.aux_eq_lem_10261]
  · have h₀ : (star P j).aux_sym_204 ((star P j).aux_sym_5734 + 1) = 0 := by
      rw [AuxStruct29.aux_sym_204, Int.ceil_add_one, Int.ceil_natCast]; omega
    have : (star P j).aux_sym_7152 0 = AuxNs4727.const ⊥ :=
      AuxNs4727.ext (funext fun e => (AuxStruct29.aux_eq_lem_9561 _ e).trans (AuxNs4727.aux_eq_lem_1469 e).symm)
    rw [eq_of_zmod_lem_253, h₀, this, AuxNs4727.aux_lem_15493 hg, AuxNs66.aux_eq_lem_1035]

theorem mem_of_zmod_lem_6 {j : OnePoint (ZMod p)} {y : aux_sym_87 n → M.W} {m : aux_sym_87 n}
    (hy : aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 (zmodDef_184 (K := K) p j 0) n) y ∈ (aux_decl_49 P n (m.1 1)).1) {π}
    (hπ : AuxNs244 P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hm := aux_eq_lem_12824 1 m
  simp only [Equiv.Perm.one_apply] at hm
  have hd : m.1 1 + m.1 0 ≤ n := by omega
  obtain ⟨i, hi⟩ := aux_lem_31119 (Equiv.swap 0 1) hd (m := m) (by simp [Equiv.swap_apply_def]; omega)
  have e : ∀ r, (slice (Equiv.swap 0 1) hd r).1 1 = r := aux_eq_lem_8818 (Equiv.swap 0 1) hd
  have hi' : m.1 1 = i := by rw [← e, hi]
  have idx : (star P j).aux_sym_204 (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 1 + m.1 0 + 1 := by
    rw [AuxStruct29.aux_sym_204, Int.ceil_sub_natCast, Int.ceil_natCast, aux_eq_lem_9814]
    omega
  rw [eq_of_zmod_lem_253, idx]
  have := AuxNs244.mem_of_matrix_det_lem_7 P.c (𝔟 := (star P j).aux_sym_7152 _) (by rw [det_eq_lem_43]; exact one_ne_zero)
    ((star P j).aux_le_lem_2179 le_rfl (mem_of_zmod_lem_15 P hy.1 hd)) (i := i)
    (fun r => by simpa only [e, ← hi', Function.comp_apply] using lt_of_zmod_lem_16 P hy (slice (Equiv.swap 0 1) hd r))
    (hi' ▸ hπ)
  simpa only [Function.comp_apply, hi] using this

end AuxNs5490
end aux_sym_4249.aux_sym_1256
