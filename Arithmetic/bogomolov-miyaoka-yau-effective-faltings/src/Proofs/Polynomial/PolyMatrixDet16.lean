module

public import Proofs.Measure.MeasureIntegrableIntegralLe2
public import Proofs.Measure.MeasureMatrixTendsto8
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

theorem aux_lem_30747 (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ matrixDef_277 g e i j := by
  rw [matrixDef_277, coeff_mul]
  refine Finset.dvd_sum fun p hp => Dvd.dvd.mul_right ?_ _
  have hp : p.1 ≤ i := Nat.le.intro (by simpa using hp)
  rw [polyMatrixDef_9, add_pow, finsetSum_coeff]
  refine Finset.dvd_sum fun m _ => ?_
  rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · exact ((pow_dvd_pow _ (by omega)).mul_left _).mul_right _
  · simp

theorem aux_eq_zero_lem_1587 (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : matrixDef_277 g e i j = 0 := by
  have := aux_lem_30747 (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at this

theorem aux_eq_lem_1548 (a c : A) (j i : Fin e) :
    matrixDef_277 !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  have l : polyMatrixDef_9 !![1, a; 0, c] 0 = X + C a := by simp [polyMatrixDef_9]
  have l' : polyMatrixDef_9 !![1, a; 0, c] 1 = C c := by simp [polyMatrixDef_9]
  rw [matrixDef_277, l, l', ← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def aux_decl_174 (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * matrixDef_277 !![1, a; 0, c] e

theorem eq_of_matrix_lem_150 {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j.castLE h) (fun k _ hk => ?_) (by simp)]
  · simp [trunc]
  · rw [trunc, ite_eq_right fun e => hk (Fin.ext e.symm), zero_mul]

theorem aux_eq_lem_258 {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    aux_decl_174 a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [aux_decl_174, eq_of_matrix_lem_150 h, aux_eq_lem_1548]
  rfl

theorem aux_eq_lem_13681 {q : ℕ} (h : q ≤ e) (a c : ℕ) : aux_sym_9362 ℚ (aux_decl_174 (a : ℤ) c q e) = aux_decl_174 (a : ℚ) c q e := by
  ext j i
  simp [aux_eq_lem_258 h]

theorem aux_lem_5642 {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (aux_decl_174 a c q e * matrixDef_277 g e) j i := by
  rw [aux_decl_174, Matrix.mul_assoc, ← eq_of_matrix_lem_552, eq_of_matrix_lem_150 h]
  simpa [Matrix.mul_apply] using aux_lem_30747 (g := g * !![1, a; 0, c]) (j.castLE h) i
end Ring

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem le_of_matrix_lem_173 {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (aux_sym_3244 U).map t ≤ aux_sym_3244 V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (aux_iff_lem_857 _ _).2 fun k => ?_
  have : (fun _ : Unit => aux_sym_47 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [aux_sym_9294]
  rw [this]
  refine (V k).1.sum_mem fun i _ => ?_
  by_cases hi : t k i = 0
  · rw [hi, zero_smul]; exact (V k).1.zero_mem
  · exact (V k).1.smul_mem _ (h k i hi ((aux_iff_lem_857 _ _).1 hx i))

def aux_decl_4 (z : M.F) (R e : ℕ) : M.Sub (Fin e) := aux_sym_3244 fun j : Fin e => z.step (R - j)
def aux_sym_118 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) := (aux_decl_4 z R e).map (matrixDef_277 g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem aux_eq_lem_13415 : aux_sym_118 1 z R e = aux_decl_4 z R e := by rw [aux_sym_118, matrix_eq_lem_212, AuxStruct26.Sub.aux_lem_78]

theorem aux_le_lem_10671 (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) : aux_sym_118 g' z R e ≤ aux_sym_118 g z R e := by
  have e₁ : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit).symm
  have e₂ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.mul_smul]
    simp [Matrix.mul_apply, h]
  rw [aux_sym_118, e₁, eq_of_matrix_lem_552, ← AuxStruct26.Sub.aux_eq_lem_195]
  refine aux_lem_91 _ (le_of_matrix_lem_173 fun k i hk => z.anti (sub_le_sub_left ?_ _))
  exact_mod_cast not_lt.1 fun hlt => hk (aux_eq_zero_lem_1587 e₂ hlt)

theorem eq_of_det_lem_25 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    aux_sym_118 g' z R e = aux_sym_118 g z R e :=
  le_antisymm (aux_le_lem_10671 hg h) (aux_le_lem_10671 hg' (by linear_combination -h))

theorem eq_of_det_lem_40 (hγ : γ.det ≠ 0) : (aux_sym_118 (g * γ) z R e).aux_sym_254 (matrixDef_277 γ e) = aux_sym_118 g z R e := by
  rw [aux_sym_118, eq_of_matrix_lem_552, ← AuxStruct26.Sub.aux_eq_lem_195, aux_eq_lem_126,
    eq_of_matrix_lem_11 (Matrix.nonsing_inv_mul _ (det_ne_zero_of_matrix_lem_22 hγ e).isUnit), sup_bot_eq, aux_sym_118]

theorem aux_eq_lem_2154 (hz : AuxNs2652 z R) (he : 2 * R ≤ e) : aux_decl_4 z R e = (aux_sym_640 z R).aux_sym_254 (trunc K (2 * R) e) := by
  have aux_sym_6670 : ∀ x : Fin e → M.W, aux_sym_47 M.W (trunc K (2 * R) e) x = fun j => x (j.castLE he) := fun x =>
    eq_of_matrix_lem_220 _ _ (fun j => by simp [trunc]) (fun j i h => by simpa [trunc] using fun e => h (Fin.ext e.symm)) x
  refine aux_eq_lem_16641 fun x => ?_
  rw [iff_of_matrix_lem, aux_sym_6670, aux_decl_4, aux_sym_640, aux_iff_lem_857, aux_iff_lem_857]
  refine ⟨fun h j => h (j.castLE he), fun h j => ?_⟩
  rcases lt_or_ge (j : ℕ) (2 * R) with hj | hj
  · exact h ⟨j, hj⟩
  · have hj : 2 * (R : ℝ) ≤ (j : ℕ) := by exact_mod_cast hj
    rw [top_le_iff.1 (hz.2.1.ge.trans (z.anti (show (R : ℝ) - (j : ℕ) ≤ -R by linarith)))]
    exact aux_lem_554 _

theorem eq_of_det_lem_14 {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a]) (hz : AuxNs2652 z R)
    (he : 2 * R ≤ e) : aux_sym_118 g z R e = (aux_sym_640 z R).aux_sym_254 (aux_decl_174 a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simpa using hc
  rw [← eq_of_det_lem_40 hγ, aux_decl_174, ← aux_eq_lem_255, ← aux_eq_lem_2154 hz he, ← aux_eq_lem_13415,
    eq_of_det_lem_25 (g := 1) (by simp) (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ)]
  simp [Matrix.mul_apply, h, mul_comm]

variable {k : ℕ} {D D' : AuxStruct29 M k}

theorem aux_eq_lem_5943 (D : AuxStruct29 M k) (e : ℕ) : D.aux_decl_973 e = ⨅ v, aux_sym_118 (D.g v) (D.z v) (D.R v) e := rfl

theorem aux_eq_lem_16205 (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.aux_decl_973 e = D.aux_decl_973 e := by
  rw [aux_eq_lem_5943, aux_eq_lem_5943, hz, hR]
  exact iInf_congr fun v => eq_of_det_lem_25 (D.det v) (D'.det v) (by rw [hg, mul_comm])

theorem aux_eq_lem_2577 (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) {p : K × K} (hp : D.aux_sym_10349 p) :
    D'.aux_sym_10349 p ∧ D'.aux_sym_347 p = D.aux_sym_347 p := by
  have hp' : D'.aux_sym_10349 p := ⟨hp.1, fun v => by rw [AuxStruct29.aux_sym_378, hg]; exact hp.2 v⟩
  refine ⟨hp', aux_sym_6440.ext (funext fun a => ?_)⟩
  have idx : D'.aux_sym_204 a = D.aux_sym_204 a := by rw [AuxStruct29.aux_sym_204, AuxStruct29.aux_sym_5734, hR]; rfl
  rw [D'.aux_eq_lem_9223 hp', D.aux_eq_lem_9223 hp, aux_eq_lem_16205 hg hz hR, idx]

theorem aux_eq_lem_2580 (D : AuxStruct29 M (k + 1)) (D₀ : AuxStruct29 M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.aux_decl_973 e = D₀.aux_decl_973 e ⊓ aux_sym_118 (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have aux_sym_1626 : ∀ v, aux_sym_118 (D₀.g v) (D₀.z v) (D₀.R v) e = aux_sym_118 (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e :=
    fun v => by rw [hz, hR]; exact eq_of_det_lem_25 (D.det _) (D₀.det v) (by rw [hg, mul_comm])
  rw [aux_eq_lem_5943, aux_eq_lem_5943]
  simp only [aux_sym_1626]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  cases v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem sum_eq_lem_274 (D : AuxStruct29 M k) (he : 2 * D.aux_sym_5734 ≤ e) :
    aux_sym_3844.aux_sym_6360 (D.aux_decl_973 e) = (e - 2 * D.aux_sym_5734) * M.aux_sym_127 + ∑ v, ((D.z v).aux_sym_181 + D.R v * M.aux_sym_127) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.sum_eq_lem_808]
  push_cast
  ring

theorem aux_eq_lem_4318 (hz : AuxNs2652 z R) : aux_sym_3844.aux_sym_6360 (aux_sym_640 z R) = z.aux_sym_181 + R * M.aux_sym_127 := by
  rw [aux_sym_640, sum_eq_lem_866, hz.aux_sym_5814, ← Fin.sum_univ_eq_sum_range fun i => aux_sym_3844.aux_sym_6360 (z.step (R - i))]

end AuxNs2728
end aux_sym_4249
