module
public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasurePolyDet3
public import Proofs.Measure.MeasurePolyMatrix14
public import Proofs.Measure.MeasureIntegralTendsto6
import Proofs.Measure.MeasureIntegralPolyEq3
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasurePolyMatrixEq16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {A : aux_sym_279}

theorem aux_ne_zero_lem_155 {K : Type} [Field K] {x y : K × K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.1 * y.2 = x.2 * y.1) : ∃ c : K, c ≠ 0 ∧ x = c • y := by
  by_cases h2 : y.2 = 0
  · have h1 : y.1 ≠ 0 := fun h1 => hy (Prod.ext h1 h2)
    have hx2 : x.2 = 0 := by
      have h' : x.2 * y.1 = 0 := by rw [← h, h2, mul_zero]
      exact (mul_eq_zero.1 h').resolve_right h1
    refine ⟨x.1 / y.1, fun hc => hx (Prod.ext ?_ hx2), Prod.ext ?_ ?_⟩
    · rcases div_eq_zero_iff.1 hc with h' | h'
      · exact h'
      · exact absurd h' h1
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [h2, mul_zero]
      exact hx2
  · refine ⟨x.2 / y.2, fun hc => hx ?_, Prod.ext ?_ ?_⟩
    · have hx2 : x.2 = 0 := by
        rcases div_eq_zero_iff.1 hc with h' | h'
        · exact h'
        · exact absurd h' h2
      have h' : x.1 * y.2 = 0 := by rw [h, hx2, zero_mul]
      exact Prod.ext ((mul_eq_zero.1 h').resolve_right h2) hx2
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h2]
      exact h
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_cancel₀ _ h2]

theorem aux_ne_zero_lem_670 {K : Type} [Field K] (s : OnePoint K) : aux_sym_10033.aux_sym_283 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [aux_sym_10033.aux_sym_283]
  | coe a => simp [aux_sym_10033.aux_sym_283]

theorem aux_ne_zero_lem_1058 {K : Type} [Field K] (P : ℕ) [CharP K P] (hP : P ≠ 1) {p : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) : ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  have h1 : (p.1 : K) = 0 := congrArg Prod.fst h
  have h2 : (p.2 : K) = 0 := congrArg Prod.snd h
  rw [CharP.intCast_eq_zero_iff K P] at h1 h2
  obtain ⟨a, b, hab⟩ := hp
  have h3 : (P : ℤ) ∣ 1 := by rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 b)
  exact hP (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h3)

theorem eq_of_matrix_lem_73 {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n] (t : Matrix m n ℤ) (i : m) (j : n) :
    aux_sym_9362 K t i j = (t i j : K) := by
  simp [aux_sym_9362]

theorem det_eq_of_matrix_lem_38 {K : Type} [Field K] (t : Matrix (Fin 2) (Fin 2) ℤ) (h : t.det = 1) :
    (aux_sym_9362 K t).det = 1 := by
  have e : aux_sym_9362 K t = (Int.castRingHom K).mapMatrix t := by
    ext i j
    simp [eq_of_matrix_lem_73]
  rw [e, ← RingHom.map_det, h, map_one]

def matrixDetDef_15 {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v w => aux_sym_9587 v 0 0 * aux_sym_9587 w 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) : aux_sym_10033.AuxStruct29 A.M k where
  g v := aux_sym_9362 ℚ (aux_sym_9587 v)
  det v := by
    rw [det_eq_of_matrix_lem_38 _ (aux_sym_6395 v)]
    exact one_ne_zero
  aux_sym_6434 v w hvw := by
    simp only [eq_of_matrix_lem_73]
    exact_mod_cast sub_ne_zero.1 (hap hvw)
  z := y
  R _ := R
  int := hy

theorem aux_eq_lem_1711 {L : Type*} [aux_sym_7861 L] (x : aux_sym_6440 L) : x.aux_sym_366 0 = x :=
  aux_sym_6440.ext (funext fun a => by simp)

theorem aux_lem_5951 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {z : M.F} {R : ℕ} (h : aux_sym_10033.AuxNs2652 z R) :
    aux_sym_740 z R := by
  refine ⟨h.2.1, fun a ha => ?_⟩
  rw [h.1 a]
  refine le_antisymm ?_ bot_le
  rw [← h.2.2]
  apply z.anti
  have h1 : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have h2 : (R : ℤ) + 1 ≤ ⌈a⌉ := h1
  exact_mod_cast h2

theorem aux_eq_lem_7153 {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) {x y : K × K}
    (hx : x ≠ 0) (hy : D.aux_sym_10349 y) (h : x.1 * y.2 = x.2 * y.1) : D.aux_sym_228.aux_sym_347 x = D.aux_sym_347 y := by
  obtain ⟨c, hc, rfl⟩ := aux_ne_zero_lem_155 hx hy.1 h
  rw [aux_sym_10033.sum_eq_lem_482 D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp [aux_eq_lem_1711]) (fun w hw => absurd (Set.mem_range_self w) hw) y c hc]
  simp only [Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, aux_eq_lem_1711]
  exact aux_sym_10033.AuxStruct29.aux_eq_lem_13012 D hy
theorem of_matrix_det_lem_11 {k : ℕ} {aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v w => aux_sym_9587 v 0 0 * aux_sym_9587 w 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, aux_sym_9587 v 0 0 * p.1 + aux_sym_9587 v 0 1 * p.2 ≠ 0) (y : Fin k → A.M.F) (R : ℕ) (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) :
    (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R hy).aux_sym_10349 (aux_sym_154 p) := by
  refine ⟨aux_ne_zero_lem_1058 0 zero_ne_one hp, fun v => ?_⟩
  show aux_sym_9362 ℚ (aux_sym_9587 v) 0 0 * (p.1 : ℚ) + aux_sym_9362 ℚ (aux_sym_9587 v) 0 1 * (p.2 : ℚ) ≠ 0
  rw [eq_of_matrix_lem_73, eq_of_matrix_lem_73]
  exact_mod_cast hoff v

theorem eq_of_matrix_det_lem_15 {k : ℕ} {aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v w => aux_sym_9587 v 0 0 * aux_sym_9587 w 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, aux_sym_9587 v 0 0 * p.1 + aux_sym_9587 v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint ℚ}
    (hnd : ∀ v, (aux_sym_9587 v 0 0 : ℚ) * (aux_sym_10033.aux_sym_283 (nd v)).1 + (aux_sym_9587 v 0 1 : ℚ) * (aux_sym_10033.aux_sym_283 (nd v)).2 = 0)
    {N : Finset (OnePoint ℚ)} (hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hz : ∀ v, aux_sym_10033.AuxNs2652 (z (nd v)) R) {s : OnePoint ℚ} (hs : (aux_sym_10033.aux_sym_283 s).1 * p.2 = (aux_sym_10033.aux_sym_283 s).2 * p.1) :
    aux_sym_7634 N z R s = (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz).aux_sym_347 (aux_sym_154 p) := by
  rw [aux_eq_lem_453 (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz) N z R nd hN
    (fun v => by
      show aux_sym_9362 ℚ (aux_sym_9587 v) 0 0 * (aux_sym_10033.aux_sym_283 (nd v)).1 + aux_sym_9362 ℚ (aux_sym_9587 v) 0 1 * (aux_sym_10033.aux_sym_283 (nd v)).2 = 0
      rw [eq_of_matrix_lem_73, eq_of_matrix_lem_73]
      exact hnd v) (fun v => rfl) (fun v => le_rfl) s]
  exact aux_eq_lem_7153 _ (aux_ne_zero_lem_670 s) (of_matrix_det_lem_11 aux_sym_6395 hap hp hoff _ R hz) hs

end aux_sym_9833
