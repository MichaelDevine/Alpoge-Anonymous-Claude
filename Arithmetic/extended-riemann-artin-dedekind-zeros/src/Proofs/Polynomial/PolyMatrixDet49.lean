module

public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasureMatrixTendsto16
public import Proofs.General.AuxModule21

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2728
open aux_sym_10033 AuxStruct26.Sub

section Ring
variable {A : Type} [CommRing A] {g : Matrix (Fin 2) (Fin 2) A} {e : ℕ}

private theorem coeff_lem_6 (a b : A) (n k : ℕ) :
    b ^ (n - k) ∣ ((C a * X + C b) ^ n).coeff k := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rw [pow_succ, mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
    rcases k with _ | k
    · simpa [pow_succ] using mul_dvd_mul (ih 0) (dvd_refl b)
    · rw [coeff_mul_X, coeff_mul_C]
      refine dvd_add (by simpa using (ih k).mul_right a) ?_
      refine (pow_dvd_pow b (by omega : n + 1 - (k + 1) ≤ n - (k + 1) + 1)).trans ?_
      rw [pow_succ]
      exact mul_dvd_mul (ih (k + 1)) dvd_rfl

theorem aux_lem_30747 (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ matrixDef_277 g e i j := by
  unfold matrixDef_277 polyMatrixDef_9
  rw [coeff_mul]
  refine Finset.dvd_sum fun x hx => Dvd.dvd.mul_right ?_ _
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  exact (pow_dvd_pow _ (by omega)).trans (coeff_lem_6 _ _ _ _)

theorem aux_eq_zero_lem_1587 (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : matrixDef_277 g e i j = 0 := by
  have hdvd := aux_lem_30747 (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at hdvd

theorem aux_eq_lem_1548 (a c : A) (j i : Fin e) :
    matrixDef_277 !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  simp only [matrixDef_277, polyMatrixDef_9]
  simp
  rw [← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def aux_decl_174 (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * matrixDef_277 !![1, a; 0, c] e

private theorem aux_eq_lem_8714 {q : ℕ} (h : q ≤ e) : trunc A q e = aux_sym_10991 A (Fin.castLE h) := by
  ext j i
  simp only [trunc, aux_sym_10991, Fin.ext_iff, Fin.val_castLE, eq_comm]

theorem eq_of_matrix_lem_150 {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  simp [aux_eq_lem_8714 h, Matrix.mul_apply, aux_sym_10991]

theorem aux_eq_lem_258 {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    aux_decl_174 a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [aux_decl_174, eq_of_matrix_lem_150 h, aux_eq_lem_1548]
  rfl

theorem aux_eq_lem_13681 {q : ℕ} (h : q ≤ e) (a c : ℕ) :
    aux_sym_9362 ℚ (aux_decl_174 (a : ℤ) c q e) = aux_decl_174 (a : ℚ) c q e := by
  ext j i
  simp [aux_sym_9362, aux_eq_lem_258 h]

theorem aux_lem_5642 {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (aux_decl_174 a c q e * matrixDef_277 g e) j i := by
  have hg : (g * !![1, a; 0, c]) 0 1 = g 0 0 * a + g 0 1 * c := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [aux_decl_174, Matrix.mul_assoc, ← eq_of_matrix_lem_552, eq_of_matrix_lem_150 h, ← hg]
  exact aux_lem_30747 (j.castLE h) i

end Ring

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem le_of_matrix_lem_173 {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (aux_sym_3244 U).map t ≤ aux_sym_3244 V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (aux_iff_lem_857 V _).2 fun k => ?_
  simp only [aux_sym_9294]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hki : t k i = 0
  · simp only [hki, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ (t k i) (h k i hki ((aux_iff_lem_857 U x).1 hx i))

def aux_decl_4 (z : M.F) (R e : ℕ) : M.Sub (Fin e) := aux_sym_3244 fun j : Fin e => z.step (R - j)
def aux_sym_118 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) :=
  (aux_decl_4 z R e).map (matrixDef_277 g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem aux_eq_lem_13415 : aux_sym_118 1 z R e = aux_decl_4 z R e := by
  simp [aux_sym_118, matrix_eq_lem_212]

theorem aux_le_lem_10671 (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    aux_sym_118 g' z R e ≤ aux_sym_118 g z R e := by
  have hτ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(g.det)⁻¹) * h
  unfold aux_sym_118
  rw [← Matrix.nonsing_inv_mul_cancel_right g g' (isUnit_iff_ne_zero.2 hg), eq_of_matrix_lem_552,
    ← AuxStruct26.Sub.aux_eq_lem_195]
  exact AuxStruct26.Sub.aux_lem_91 _ (le_of_matrix_lem_173 fun _ _ hki => z.anti (sub_le_sub_left (Nat.cast_le.2
    (not_lt.1 fun hlt => hki (aux_eq_zero_lem_1587 hτ hlt))) _))

theorem eq_of_det_lem_25 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    aux_sym_118 g' z R e = aux_sym_118 g z R e :=
  le_antisymm (aux_le_lem_10671 hg h) (aux_le_lem_10671 hg' (by linear_combination -h))

theorem eq_of_det_lem_40 (hγ : γ.det ≠ 0) : (aux_sym_118 (g * γ) z R e).aux_sym_254 (matrixDef_277 γ e) = aux_sym_118 g z R e := by
  have hu : IsUnit (matrixDef_277 γ e).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_22 hγ e)
  unfold aux_sym_118
  rw [eq_of_matrix_lem_552, ← AuxStruct26.Sub.aux_eq_lem_195,
    AuxStruct26.Sub.eq_of_matrix_lem_882 (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu),
    AuxStruct26.Sub.aux_eq_lem_255, Matrix.nonsing_inv_mul _ hu, AuxStruct26.Sub.aux_lem_27450]

theorem aux_eq_lem_2154 (hz : AuxNs2652 z R) (he : 2 * R ≤ e) :
    aux_decl_4 z R e = (aux_sym_640 z R).aux_sym_254 (trunc K (2 * R) e) := by
  ext x
  rw [aux_eq_lem_8714 he, AuxStruct26.Sub.aux_iff_lem_777, aux_sym_640, aux_iff_lem_857, aux_decl_4, aux_iff_lem_857]
  refine ⟨fun hx i => by simpa using hx (i.castLE he), fun hx j => ?_⟩
  by_cases hj : (j : ℕ) < 2 * R
  · simpa using hx ⟨j, hj⟩
  · have hle : (2 * R : ℝ) ≤ (j : ℕ) := by exact_mod_cast not_lt.1 hj
    have htop : z.step (R - j) = ⊤ :=
      top_unique (hz.2.1.symm.le.trans (z.anti (by linarith)))
    rw [htop]
    trivial

theorem eq_of_det_lem_14 {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a])
    (hz : AuxNs2652 z R) (he : 2 * R ≤ e) :
    aux_sym_118 g z R e = (aux_sym_640 z R).aux_sym_254 (aux_decl_174 a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; simpa using hc
  have h0 : (g * !![1, a; 0, c]) 0 1 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, h, mul_comm]
  have aux_sym_6395 : (g * !![1, a; 0, c]).det ≠ 0 := by simpa [Matrix.det_mul] using mul_ne_zero hg hγ
  rw [aux_decl_174, ← eq_of_det_lem_40 (g := g) hγ, eq_of_det_lem_25 (g := 1) (by simp) aux_sym_6395 (by rw [h0]; simp),
    aux_eq_lem_13415, aux_eq_lem_2154 hz he, AuxStruct26.Sub.aux_eq_lem_255]

variable {k : ℕ} {D D' : AuxStruct29 M k}

theorem aux_eq_lem_5943 (D : AuxStruct29 M k) (e : ℕ) : D.aux_decl_973 e = ⨅ v, aux_sym_118 (D.g v) (D.z v) (D.R v) e := rfl

theorem aux_eq_lem_16205 (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.aux_decl_973 e = D.aux_decl_973 e := by
  rw [aux_eq_lem_5943, aux_eq_lem_5943, hz, hR]
  exact iInf_congr fun v => eq_of_det_lem_25 (D.det v) (D'.det v)
    (by simp [hg v, mul_comm])

theorem aux_eq_lem_2577 (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R)
    {p : K × K} (hp : D.aux_sym_10349 p) : D'.aux_sym_10349 p ∧ D'.aux_sym_347 p = D.aux_sym_347 p := by
  have hoff : D'.aux_sym_10349 p :=
    ⟨hp.1, fun v => by simpa only [AuxStruct29.aux_sym_378, congrFun (hg v) 0, congrFun (hg v) 1] using hp.2 v⟩
  have hidx : D'.aux_sym_204 = D.aux_sym_204 := funext fun a => by simp only [AuxStruct29.aux_sym_204, AuxStruct29.aux_sym_5734, hR]
  refine ⟨hoff, aux_sym_6440.ext (funext fun a => ?_)⟩
  rw [D'.aux_eq_lem_9223 hoff, D.aux_eq_lem_9223 hp, hidx, aux_eq_lem_16205 hg hz hR]

theorem aux_eq_lem_2580 (D : AuxStruct29 M (k + 1)) (D₀ : AuxStruct29 M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.aux_decl_973 e = D₀.aux_decl_973 e ⊓ aux_sym_118 (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have h₀ : ∀ v, aux_sym_118 (D₀.g v) (D₀.z v) (D₀.R v) e =
      aux_sym_118 (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e := fun v => by
    rw [hz, hR]
    exact eq_of_det_lem_25 (D.det _) (D₀.det v) (by simp [hg v, mul_comm])
  rw [aux_eq_lem_5943, aux_eq_lem_5943]
  simp only [h₀]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  induction v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem sum_eq_lem_274 (D : AuxStruct29 M k) (he : 2 * D.aux_sym_5734 ≤ e) :
    aux_sym_3844.aux_sym_6360 (D.aux_decl_973 e) = (e - 2 * D.aux_sym_5734) * M.aux_sym_127 + ∑ v, ((D.z v).aux_sym_181 + D.R v * M.aux_sym_127) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.sum_eq_lem_808 d]
  push_cast
  ring

theorem aux_eq_lem_4318 (hz : AuxNs2652 z R) : aux_sym_3844.aux_sym_6360 (aux_sym_640 z R) = z.aux_sym_181 + R * M.aux_sym_127 := by
  rw [hz.aux_sym_5814, aux_sym_640, sum_eq_lem_866, Finset.sum_range]

end AuxNs2728
end aux_sym_4249
