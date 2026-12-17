module
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasurePolyDet3
public import Proofs.Measure.MeasurePolyMatrix14
public import Proofs.Measure.MeasureMatrixDetNeZero2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A}

def aux_sym_4479 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) ℤ) (x : K × K) : K :=
  (g 0 0 : K) * x.1 + (g 0 1 : K) * x.2

open Classical in
def aux_decl_476 {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {k : ℕ} (nd : Fin k → OnePoint K)
    (z : OnePoint K → M.F) (R : ℕ) (s : OnePoint K) : M.F :=
  aux_sym_7634 (Finset.univ.image nd) z R s

theorem eq_of_matrix_lem_374 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k)
    {aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (hg : ∀ v, D.g v = aux_sym_9362 K (aux_sym_9587 v)) (v : Fin k) (x : K × K) :
    D.aux_sym_378 v x = aux_sym_4479 (aux_sym_9587 v) x := by
  simp [aux_sym_10033.AuxStruct29.aux_sym_378, aux_sym_4479, hg, eq_of_matrix_lem_73]

def matrixDetDef_37 {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v w => aux_sym_9587 v 0 0 * aux_sym_9587 w 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) (hfin : ∀ v, A.AuxNs1526 (y v)) (Hn : ℕ) (hH : ∀ v, aux_sym_109 (aux_sym_9587 v) ≤ Hn) :
    aux_sym_279.AuxNs3693 A k :=
  { matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R hy with aux_sym_9587 := aux_sym_9587, cast := fun _ => rfl, one := aux_sym_6395, fin := hfin, H := Hn, bound := hH }

theorem eq_of_matrix_det_lem_13 {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v w => aux_sym_9587 v 0 0 * aux_sym_9587 w 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) : ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R hy).aux_sym_5734 : ℝ) = k * R := by
  simp [aux_sym_10033.AuxStruct29.aux_sym_5734, matrixDetDef_15]

theorem eq_of_matrix_det_lem_86 {k : ℕ} {aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v w => aux_sym_9587 v 0 0 * aux_sym_9587 w 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, aux_sym_9587 v 0 0 * p.1 + aux_sym_9587 v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint ℚ}
    (hnd : ∀ v, aux_sym_4479 (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hz : ∀ v, aux_sym_10033.AuxNs2652 (z (nd v)) R) {s : OnePoint ℚ} (hs : (aux_sym_10033.aux_sym_283 s).1 * p.2 = (aux_sym_10033.aux_sym_283 s).2 * p.1) :
    aux_decl_476 nd z R s = (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz).aux_sym_347 (aux_sym_154 p) := by
  classical
  unfold aux_decl_476
  exact eq_of_matrix_det_lem_15 aux_sym_6395 hap hp hoff hnd (fun u => by simp) z hz hs

theorem dist_log_of_matrix_lem (hA : d.aux_decl_646 2000) {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v w => aux_sym_9587 v 0 0 * aux_sym_9587 w 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, aux_sym_109 (aux_sym_9587 v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, aux_sym_9587 v 0 0 * p.1 + aux_sym_9587 v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint ℚ) (hnd : ∀ v, aux_sym_4479 (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hfin : ∀ v, A.AuxNs1526 (z (nd v))) (hz : ∀ v, aux_sym_10033.AuxNs2652 (z (nd v)) R) (s : OnePoint ℚ)
    (hs : (aux_sym_10033.aux_sym_283 s).1 * p.2 = (aux_sym_10033.aux_sym_283 s).2 * p.1) :
    A.AuxNs1526 (aux_decl_476 nd z R s) ∧ aux_sym_740 (aux_decl_476 nd z R s) (k * R) ∧
      (aux_decl_476 nd z R s).aux_sym_181 = ∑ v, (z (nd v)).aux_sym_181 ∧
      ∃ aux_sym_3986 : Nat.Primes → ℝ, (∀ P, 0 ≤ aux_sym_3986 P) ∧
        (∀ T : Finset Nat.Primes, ∑ P ∈ T, aux_sym_3986 P * Real.log P ≤
          2 * k * R * (∑ v, d.D (z (nd v)) + 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R))) ∧
        ∀ P : Nat.Primes,
          (Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ aux_sym_9587 v 0 0 * aux_sym_9587 w 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0) →
          (∀ v, ¬ ((P : ℕ) : ℤ) ∣ aux_sym_9587 v 0 0 * p.1 + aux_sym_9587 v 0 1 * p.2) →
          ∀ aux_sym_3183 : Fin k → OnePoint (aux_sym_7243 P), (∀ v, aux_sym_4479 (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (aux_sym_3183 v)) = 0) →
          ∀ z' : OnePoint (aux_sym_7243 P) → (A.res P).M.F, (∀ v, z' (aux_sym_3183 v) = A.auxDef_6224 P (z (nd v))) →
          ∀ s' : OnePoint (aux_sym_7243 P), (aux_sym_10033.aux_sym_283 s').1 * (p.2 : aux_sym_7243 P) = (aux_sym_10033.aux_sym_283 s').2 * (p.1 : aux_sym_7243 P) →
            dist (A.auxDef_6224 P (aux_decl_476 nd z R s)) (aux_decl_476 aux_sym_3183 z' R s') ^ 2 ≤ 4 * k * R * aux_sym_3986 P := by
  classical
  set D := matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz with hD
  set E := matrixDetDef_37 aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz hfin Hn hH with hE
  have hF := eq_of_matrix_det_lem_86 aux_sym_6395 hap hp hoff hnd z hz hs
  have e1 : (E.aux_sym_5734 : ℝ) = k * R := eq_of_matrix_det_lem_13 aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have aux_sym_7858 : (∑ v, d.D (E.z v)) = ∑ v, d.D (z (nd v)) := rfl
  have h_step_13925 : aux_decl_476 nd z R s = D.aux_sym_228.aux_sym_347 (aux_sym_10033.aux_sym_283 s) := by
    unfold aux_decl_476
    exact aux_eq_lem_453 D _ z R nd (fun u => by simp) (fun v => by rw [eq_of_matrix_lem_374 D (fun _ => rfl)]; exact hnd v)
      (fun v => rfl) (fun v => le_rfl) s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    exact aux_sym_279.aux_lem_29929 D hfin (aux_sym_154 p)
  · rw [h_step_13925, ← e1]
    exact aux_lem_5951 (aux_sym_10033.AuxStruct29.aux_lem_3719 D (aux_ne_zero_lem_670 s))
  · rw [h_step_13925]
    exact aux_sym_10033.AuxStruct29.sum_eq_lem_765 D (aux_ne_zero_lem_670 s)
  · obtain ⟨aux_sym_3986, h0, hS, h_step_23599⟩ := hA.goodReduction E
    refine ⟨aux_sym_3986, h0, fun T => (hS T).trans (le_of_eq ?_), ?_⟩
    · rw [e1, e2, aux_sym_7858]
      ring_nf
    · intro P hP h_step_20811 aux_sym_3183 h_step_320 z' hz' s' hs'
      obtain ⟨E', h_step_42058⟩ := aux_sym_279.AuxNs3693.aux_exists_lem_289 E P hP
      have hg' : ∀ v, E'.g v = aux_sym_9362 (aux_sym_7243 P) (aux_sym_9587 v) := h_step_42058.1
      have hp' : ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)) ≠ 0 := aux_ne_zero_lem_1058 (P : ℕ) P.2.ne_one hp
      have h_step_18213 : E'.aux_sym_10349 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)) := by
        refine ⟨hp', fun v => ?_⟩
        rw [eq_of_matrix_lem_374 E' hg']
        show (aux_sym_9587 v 0 0 : aux_sym_7243 P) * (p.1 : aux_sym_7243 P) + (aux_sym_9587 v 0 1 : aux_sym_7243 P) * (p.2 : aux_sym_7243 P) ≠ 0
        have h1 : ((aux_sym_9587 v 0 0 * p.1 + aux_sym_9587 v 0 1 * p.2 : ℤ) : aux_sym_7243 P) ≠ 0 := by
          rw [Ne, CharP.intCast_eq_zero_iff (aux_sym_7243 P) (P : ℕ)]
          exact h_step_20811 v
        push_cast at h1
        exact h1
      have hb := (h_step_23599 P E' h_step_42058).2 p h_step_18213
      have hF' : aux_decl_476 aux_sym_3183 z' R s' = E'.aux_sym_347 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)) := by
        unfold aux_decl_476
        rw [aux_eq_lem_453 E' _ z' R aux_sym_3183 (fun u => by simp) (fun v => by rw [eq_of_matrix_lem_374 E' hg']; exact h_step_320 v)
          (fun v => by rw [h_step_42058.2.1 v, hz' v]; rfl) (fun v => by rw [h_step_42058.2.2]; exact le_rfl) s']
        exact aux_eq_lem_7153 E' (aux_ne_zero_lem_670 s') h_step_18213 hs'
      rw [hF, hF']
      calc _ ≤ 4 * (E.aux_sym_5734 : ℝ) * aux_sym_3986 P := hb
        _ = 4 * k * R * aux_sym_3986 P := by rw [e1]; ring

theorem log_sum_le_of_matrix_lem_5 (hA : d.aux_decl_646 2000) {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v w => aux_sym_9587 v 0 0 * aux_sym_9587 w 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, aux_sym_109 (aux_sym_9587 v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, aux_sym_9587 v 0 0 * p.1 + aux_sym_9587 v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint ℚ) (hnd : ∀ v, aux_sym_4479 (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hfin : ∀ v, A.AuxNs1526 (z (nd v))) (hz : ∀ v, aux_sym_10033.AuxNs2652 (z (nd v)) R) (s : OnePoint ℚ)
    (hs : (aux_sym_10033.aux_sym_283 s).1 * p.2 = (aux_sym_10033.aux_sym_283 s).2 * p.1) :
    d.D (aux_decl_476 nd z R s) ≤ ∑ v, d.D (z (nd v)) + ((k : ℝ) * R) ^ 2 * ht p +
      2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R) := by
  set E := matrixDetDef_37 aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz hfin Hn hH with hE
  have hF := eq_of_matrix_det_lem_86 aux_sym_6395 hap hp hoff hnd z hz hs
  have e1 : (E.aux_sym_5734 : ℝ) = k * R := eq_of_matrix_det_lem_13 aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have aux_sym_7858 : (∑ v, d.D (E.z v)) = ∑ v, d.D (z (nd v)) := rfl
  rw [hF]
  refine (hA.fld_2069 E p hp (of_matrix_det_lem_11 aux_sym_6395 hap hp hoff _ R hz)).trans (le_of_eq ?_)
  rw [e1, e2, aux_sym_7858]
  ring_nf

end aux_sym_9833
