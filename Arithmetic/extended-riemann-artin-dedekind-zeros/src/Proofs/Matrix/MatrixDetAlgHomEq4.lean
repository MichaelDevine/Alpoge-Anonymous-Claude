module

public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasureIntegralPolyEq3

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_86

open aux_sym_4249 aux_sym_4249.aux_sym_1256 Classical

variable (p : ℕ) [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)}

theorem finset_eq_of_zmod_lem_7 (γ : GL (Fin 2) (ZMod p)) (a b : Fin 3 → OnePoint (ZMod p)) (s s' : OnePoint (ZMod p))
    (hab : ∀ i, γ • a i = b i) (hs : γ • s = s') (z z' : OnePoint (ZMod p) → M.F)
    (hz : ∀ u, z' (γ • u) = z u) :
    aux_sym_312 p (Finset.univ.image b) z' s' = aux_sym_312 p (Finset.univ.image a) z s := by
  have aux_sym_8683 : ∀ u : OnePoint (ZMod p), aux_sym_4249.aux_sym_1256.aux_sym_138 (K := aux_sym_7932 p) p (γ • u) =
      (γ.map (algebraMap (ZMod p) (aux_sym_7932 p))) • aux_sym_4249.aux_sym_1256.aux_sym_138 (K := aux_sym_7932 p) p u :=
    fun u => OnePoint.map_smul (algebraMap (ZMod p) (aux_sym_7932 p)) γ u
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_4249.aux_sym_1256.aux_sym_138 (K := aux_sym_7932 p) p u) = u :=
    fun u => Function.leftInverse_invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (K := aux_sym_7932 p) p).injective u
  have hN : (Finset.univ.image b).map (aux_sym_4249.aux_sym_1256.aux_sym_138 (K := aux_sym_7932 p) p) =
      ((Finset.univ.image a).map (aux_sym_4249.aux_sym_1256.aux_sym_138 (K := aux_sym_7932 p) p)).image
        ((γ.map (algebraMap (ZMod p) (aux_sym_7932 p))) • ·) := by
    ext v
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [← hab i, aux_sym_8683]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [← hab i, aux_sym_8683]⟩
  unfold aux_sym_312
  rw [hN, ← hs, aux_sym_8683, ← aux_eq_lem_11481 p ((Finset.univ.image a).map (aux_sym_4249.aux_sym_1256.aux_sym_138 (K := aux_sym_7932 p) p))
    (fun v => z (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (K := aux_sym_7932 p) p) v)) (aux_sym_4249.aux_sym_1256.aux_sym_138 (K := aux_sym_7932 p) p s)
    (γ.map (algebraMap (ZMod p) (aux_sym_7932 p)))]
  refine aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 aux_sym_6589
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
  simp only [inv_smul_smul]
  rw [← aux_sym_8683, hinv, hinv, hz]

theorem zmod_lem_157 (hp : p ≠ 2) (z z' : OnePoint (ZMod p) → M.F)
    (h2 : z' ((2 : ZMod p) : OnePoint (ZMod p)) = z ((-1 : ZMod p) : OnePoint (ZMod p)))
    (h1 : z' ((1 : ZMod p) : OnePoint (ZMod p)) = z ((-2 : ZMod p) : OnePoint (ZMod p)))
    (h0 : z' ((0 : ZMod p) : OnePoint (ZMod p)) = z OnePoint.infty) :
    aux_sym_312 p {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
        ((2 : ZMod p) : OnePoint (ZMod p))} z' OnePoint.infty =
      aux_sym_312 p {((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} z
        ((0 : ZMod p) : OnePoint (ZMod p)) := by
  have h_step_21213 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 h')
  have h_step_4934 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have aux_sym_3668 : (-2 : ZMod p) ≠ 0 := neg_ne_zero.2 h_step_21213
  have aux_sym_6395 : (!![0, -2; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; simpa using h_step_21213
  set γ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ aux_sym_6395 with h_step_12806
  have hγ : (γ : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![0, -2; 1, 0] := rfl
  have h_step_40705 : γ • ((-1 : ZMod p) : OnePoint (ZMod p)) = ((2 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp [h_step_4934]
  have h_step_19181 : γ • ((-2 : ZMod p) : OnePoint (ZMod p)) = ((1 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp [aux_sym_3668, h_step_21213]
  have h_step_3152 : γ • (OnePoint.infty : OnePoint (ZMod p)) = ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_infty_eq_ite, hγ]
    simp
  have hγs : γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp
  let a : Fin 3 → OnePoint (ZMod p) :=
    ![((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty]
  let b : Fin 3 → OnePoint (ZMod p) :=
    ![((2 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), ((0 : ZMod p) : OnePoint (ZMod p))]
  have hab : ∀ i, γ • a i = b i := by
    intro i
    fin_cases i
    · exact h_step_40705
    · exact h_step_19181
    · exact h_step_3152
  have hz : ∀ u, (fun v => z (γ⁻¹ • v)) (γ • u) = z u := fun u => by simp only [inv_smul_smul]
  have h_step_7688 := finset_eq_of_zmod_lem_7 p γ a b _ _ hab hγs z (fun v => z (γ⁻¹ • v)) hz
  have hA : Finset.univ.image a = {((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)),
      OnePoint.infty} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, a, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    constructor
    · rintro (h | h | h) <;> simp [← h]
    · rintro (h | h | h) <;> simp [h]
  have hB : Finset.univ.image b = {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
      ((2 : ZMod p) : OnePoint (ZMod p))} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, b, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    constructor
    · rintro (h | h | h) <;> simp [← h]
    · rintro (h | h | h) <;> simp [h]
  rw [hA, hB] at h_step_7688
  rw [← h_step_7688]
  have aux_sym_3241 : γ⁻¹ • ((2 : ZMod p) : OnePoint (ZMod p)) = ((-1 : ZMod p) : OnePoint (ZMod p)) :=
    inv_smul_eq_iff.2 h_step_40705.symm
  have hi1 : γ⁻¹ • ((1 : ZMod p) : OnePoint (ZMod p)) = ((-2 : ZMod p) : OnePoint (ZMod p)) :=
    inv_smul_eq_iff.2 h_step_19181.symm
  have aux_sym_8999 : γ⁻¹ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := inv_smul_eq_iff.2 h_step_3152.symm
  unfold aux_sym_312
  refine aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  have hinv : Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_4249.aux_sym_1256.aux_sym_138 (K := aux_sym_7932 p) p u) = u :=
    Function.leftInverse_invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (K := aux_sym_7932 p) p).injective u
  simp only [hinv]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · rw [h0, aux_sym_8999]
  · rw [h1, hi1]
  · rw [h2, aux_sym_3241]

end aux_sym_10207.aux_sym_86
