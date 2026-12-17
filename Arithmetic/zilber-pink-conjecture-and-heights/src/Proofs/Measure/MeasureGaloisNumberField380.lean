module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Measure.MeasurePolyDet3
public import Proofs.Measure.MeasurePolyMatrix14
public import Proofs.Measure.MeasureMatrixDet36
public import Proofs.Measure.MeasureGaloisNumberFieldEq138
import Proofs.Ideal.IdealRingHom2
import Proofs.Measure.MeasureIntegralPolyEq3
import Proofs.Measure.MeasureIntegrableIntegralLe35

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def matrixRingHomDef_4 {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (x : K × K) : K :=
  f (g 0 0) * x.1 + f (g 0 1) * x.2

theorem eq_of_matrix_lem_374 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) (f : 𝓞 L →+* K)
    {aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hg : ∀ v, D.g v = (aux_sym_9587 v).map f) (v : Fin k) (x : K × K) :
    D.aux_sym_378 v x = matrixRingHomDef_4 f (aux_sym_9587 v) x := by
  simp [aux_sym_10033.AuxStruct29.aux_sym_378, matrixRingHomDef_4, hg]

def matrixDetDef_37 (w : AuxNs1686 L) {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) (hfin : ∀ v, w.AuxNs1526 (y v)) (Hn : ℕ) (h_step_38948 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((aux_sym_9587 v i j : 𝓞 L) : L) ≤ Hn) : w.AuxNs4061 k :=
  { matrixDetDef_15 w aux_sym_9587 aux_sym_6395 hap y R hy with
    aux_sym_9587 := aux_sym_9587
    cast := fun _ => rfl
    one := aux_sym_6395
    fin := hfin
    H := Hn
    one_le := h_step_38948
    bound := hH }

theorem eq_of_matrix_det_lem_13 (w : AuxNs1686 L) {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) : ((matrixDetDef_15 w aux_sym_9587 aux_sym_6395 hap y R hy).aux_sym_5734 : ℝ) = k * R := by
  simp [aux_sym_10033.AuxStruct29.aux_sym_5734, matrixDetDef_15]

theorem eq_of_matrix_det_lem_86 (w : AuxNs1686 L) {k : ℕ} {aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, aux_sym_9587 v 0 0 * p.1 + aux_sym_9587 v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, matrixRingHomDef_4 (algebraMap (𝓞 L) L) (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) (z : OnePoint L → w.W.M.F) {R : ℕ}
    (hz : ∀ v, aux_sym_10033.AuxNs2652 (z (nd v)) R) {s : OnePoint L} (hs : (aux_sym_10033.aux_sym_283 s).1 * (p.2 : L) = (aux_sym_10033.aux_sym_283 s).2 * (p.1 : L)) :
    aux_decl_476 nd z R s = (matrixDetDef_15 w aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz).aux_sym_347 ((p.1 : L), (p.2 : L)) := by
  classical
  unfold aux_decl_476
  exact eq_of_matrix_det_lem_15 w aux_sym_6395 hap hp hoff hnd (fun u => by simp) z hz hs

theorem dist_log_of_matrix_lem (w : AuxNs1686 L) {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) {Hn : ℕ} (h_step_38948 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((aux_sym_9587 v i j : 𝓞 L) : L) ≤ Hn) {p : 𝓞 L × 𝓞 L} (hp : IsCoprime p.1 p.2)
    (hp₁ : NumberField.house (p.1 : L) ≤ Hn) (hp₂ : NumberField.house (p.2 : L) ≤ Hn)
    (hoff : ∀ v, aux_sym_9587 v 0 0 * p.1 + aux_sym_9587 v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, matrixRingHomDef_4 (algebraMap (𝓞 L) L) (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.AuxNs1526 (z (nd v))) (hz : ∀ v, aux_sym_10033.AuxNs2652 (z (nd v)) R)
    (s : OnePoint L) (hs : (aux_sym_10033.aux_sym_283 s).1 * (p.2 : L) = (aux_sym_10033.aux_sym_283 s).2 * (p.1 : L)) :
    w.AuxNs1526 (aux_decl_476 nd z R s) ∧ aux_sym_740 (aux_decl_476 nd z R s) (k * R) ∧
      (aux_decl_476 nd z R s).aux_sym_181 = ∑ v, (z (nd v)).aux_sym_181 ∧
      ∃ aux_sym_3986 : aux_sym_360 L → ℝ, (∀ q, 0 ≤ aux_sym_3986 q) ∧
        (∀ T : Finset (aux_sym_360 L), ∑ q ∈ T, aux_sym_3986 q * w.logCardDef_9 q ≤
          2 * k * R * (∑ v, w.aux_decl_136 (z (nd v)) + w.aux_sym_9065 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R))) ∧
        ∀ q : aux_sym_360 L,
          (Pairwise fun v v' => q.1.ι (aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0) ≠ 0) →
          (∀ v, q.1.ι (aux_sym_9587 v 0 0 * p.1 + aux_sym_9587 v 0 1 * p.2) ≠ 0) →
          ∀ aux_sym_3183 : Fin k → OnePoint (aux_sym_7243 q.1.P), (∀ v, matrixRingHomDef_4 q.1.ι (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (aux_sym_3183 v)) = 0) →
          ∀ z' : OnePoint (aux_sym_7243 q.1.P) → (w.A.res q.1.P).M.F, (∀ v, z' (aux_sym_3183 v) = w.auxDef_6224 q (z (nd v))) →
          ∀ s' : OnePoint (aux_sym_7243 q.1.P), (aux_sym_10033.aux_sym_283 s').1 * q.1.ι p.2 = (aux_sym_10033.aux_sym_283 s').2 * q.1.ι p.1 →
            dist (w.auxDef_6224 q (aux_decl_476 nd z R s)) (aux_decl_476 aux_sym_3183 z' R s') ^ 2 ≤ 4 * k * R * aux_sym_3986 q := by
  classical
  set D := matrixDetDef_15 w aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz with hD
  set E := matrixDetDef_37 w aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz hfin Hn h_step_38948 hH with hE
  have hF := eq_of_matrix_det_lem_86 w aux_sym_6395 hap hp hoff hnd z hz hs
  have e1 : (E.aux_sym_5734 : ℝ) = k * R := eq_of_matrix_det_lem_13 w aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have aux_sym_7858 : (∑ v, w.aux_decl_136 (E.z v)) = ∑ v, w.aux_decl_136 (z (nd v)) := rfl
  have h_step_17753 : D.aux_sym_10349 ((p.1 : L), (p.2 : L)) := of_matrix_det_lem_11 w aux_sym_6395 hap hp hoff _ R hz
  have h_step_13925 : aux_decl_476 nd z R s = D.aux_sym_228.aux_sym_347 (aux_sym_10033.aux_sym_283 s) := by
    unfold aux_decl_476
    exact aux_eq_lem_453 D _ z R nd (fun u => by simp)
      (fun v => by rw [eq_of_matrix_lem_374 D (algebraMap (𝓞 L) L) (fun _ => rfl)]; exact hnd v)
      (fun v => rfl) (fun v => le_rfl) s
  have hp0 : p ≠ 0 := fun h0 => by
    have h1 : p.1 = 0 := congrArg Prod.fst h0
    have h2 : p.2 = 0 := congrArg Prod.snd h0
    rw [h1, h2] at hp
    exact not_isCoprime_zero_zero hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    have hN : w.AuxNs1526 (D.aux_sym_228.aux_sym_347 ((p.1 : L), (p.2 : L))) := (w.fld_2853.node E p Hn hp0 h_step_38948 hp₁ hp₂).1
    rwa [aux_sym_10033.AuxStruct29.aux_eq_lem_13012 D h_step_17753] at hN
  · rw [h_step_13925, ← e1]
    exact aux_lem_5951 (aux_sym_10033.AuxStruct29.aux_lem_3719 D (aux_ne_zero_lem_670 s))
  · rw [h_step_13925]
    exact aux_sym_10033.AuxStruct29.sum_eq_lem_765 D (aux_ne_zero_lem_670 s)
  · obtain ⟨aux_sym_3986, h0, hS, h_step_23599⟩ := w.fld_2853.goodReduction E
    refine ⟨aux_sym_3986, h0, fun T => (hS T).trans (le_of_eq ?_), ?_⟩
    · rw [e1, e2, aux_sym_7858]
      ring_nf
    · intro q h_step_49469 h_step_17033 aux_sym_3183 h_step_320 z' hz' s' hs'
      let E' : aux_sym_10033.AuxStruct29 (w.A.res q.1.P).M k :=
        { g := fun v => (aux_sym_9587 v).map q.1.ι
          det := fun v => by
            rw [det_eq_of_matrix_ring_hom_lem_2 _ _ (aux_sym_6395 v)]
            exact one_ne_zero
          aux_sym_6434 := fun v v' hvv' => of_ring_hom_lem_89 _ (h_step_49469 hvv')
          z := fun v => w.auxDef_6224 q (z (nd v))
          R := fun _ => R
          int := fun v => (w.res q).aux_lem_19919 (hz v) }
      have h_step_42058 : E.AuxNs3959 q E' := ⟨fun v => rfl, fun v => rfl, rfl⟩
      have hp' : (q.1.ι p.1, q.1.ι p.2) ≠ 0 := by
        intro h0
        have hc := hp.map q.1.ι
        rw [show q.1.ι p.1 = 0 from congrArg Prod.fst h0, show q.1.ι p.2 = 0 from congrArg Prod.snd h0] at hc
        exact not_isCoprime_zero_zero hc
      have h_step_18213 : E'.aux_sym_10349 (q.1.ι p.1, q.1.ι p.2) := by
        refine ⟨hp', fun v => ?_⟩
        rw [eq_of_matrix_lem_374 E' q.1.ι (fun _ => rfl)]
        have h1 := h_step_17033 v
        rw [map_add, map_mul, map_mul] at h1
        exact h1
      have hb := (h_step_23599 q E' h_step_42058).2 p h_step_18213
      have hF' : aux_decl_476 aux_sym_3183 z' R s' = E'.aux_sym_347 (q.1.ι p.1, q.1.ι p.2) := by
        unfold aux_decl_476
        rw [aux_eq_lem_453 E' _ z' R aux_sym_3183 (fun u => by simp)
          (fun v => by rw [eq_of_matrix_lem_374 E' q.1.ι (fun _ => rfl)]; exact h_step_320 v)
          (fun v => (hz' v).symm) (fun v => le_rfl) s']
        exact aux_eq_lem_7153 E' (aux_ne_zero_lem_670 s') h_step_18213 hs'
      rw [hF, hF']
      calc _ ≤ 4 * (E.aux_sym_5734 : ℝ) * aux_sym_3986 q := hb
        _ = 4 * k * R * aux_sym_3986 q := by rw [e1]; ring

theorem log_sum_le_of_matrix_lem_5 (w : AuxNs1686 L) {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) {Hn : ℕ} (h_step_38948 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((aux_sym_9587 v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, aux_sym_9587 v 0 0 * (p.1 : 𝓞 L) + aux_sym_9587 v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, matrixRingHomDef_4 (algebraMap (𝓞 L) L) (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.AuxNs1526 (z (nd v))) (hz : ∀ v, aux_sym_10033.AuxNs2652 (z (nd v)) R)
    (s : OnePoint L) (hs : (aux_sym_10033.aux_sym_283 s).1 * (p.2 : L) = (aux_sym_10033.aux_sym_283 s).2 * (p.1 : L)) :
    w.aux_decl_136 (aux_decl_476 nd z R s) ≤ ∑ v, w.aux_decl_136 (z (nd v)) +
      w.aux_sym_9065 * ((k : ℝ) * R) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * R + 1)) + ht p) := by
  have hc1 : (((p.1 : 𝓞 L)) : L) = (p.1 : L) := map_intCast (algebraMap (𝓞 L) L) p.1
  have aux_sym_514 : (((p.2 : 𝓞 L)) : L) = (p.2 : L) := map_intCast (algebraMap (𝓞 L) L) p.2
  set E := matrixDetDef_37 w aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz hfin Hn h_step_38948 hH with hE
  have hF : aux_decl_476 nd z R s = E.aux_sym_347 ((p.1 : L), (p.2 : L)) := by
    rw [eq_of_matrix_det_lem_86 (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w aux_sym_6395 hap hp.intCast hoff hnd z hz
      (by simpa [hc1, aux_sym_514] using hs)]
    simp only [hc1, aux_sym_514]
    rfl
  have h_step_17753 : E.aux_sym_10349 ((p.1 : L), (p.2 : L)) := by
    have h := of_matrix_det_lem_11 (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w aux_sym_6395 hap hp.intCast hoff (fun v => z (nd v)) R hz
    simp only [hc1, aux_sym_514] at h
    exact h
  have e1 : (E.aux_sym_5734 : ℝ) = k * R := eq_of_matrix_det_lem_13 w aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have aux_sym_7858 : (∑ v, w.aux_decl_136 (E.z v)) = ∑ v, w.aux_decl_136 (z (nd v)) := rfl
  rw [hF]
  refine (((w.fld_2853.aux_sym_6848 E).2 p hp h_step_17753).2).trans (le_of_eq ?_)
  rw [e1, e2, aux_sym_7858]

theorem number_field_log_le_of_matrix_lem (w : AuxNs1686 L) {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) {Hn : ℕ} (h_step_38948 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((aux_sym_9587 v i j : 𝓞 L) : L) ≤ Hn) (u : 𝓞 L)
    (hoff : ∀ v, aux_sym_9587 v 0 0 * u + aux_sym_9587 v 0 1 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, matrixRingHomDef_4 (algebraMap (𝓞 L) L) (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.AuxNs1526 (z (nd v))) (hz : ∀ v, aux_sym_10033.AuxNs2652 (z (nd v)) R)
    (s : OnePoint L) (hs : (aux_sym_10033.aux_sym_283 s).1 = (aux_sym_10033.aux_sym_283 s).2 * (u : L)) :
    w.aux_decl_136 (aux_decl_476 nd z R s) ≤ ∑ v, w.aux_decl_136 (z (nd v)) +
      w.aux_sym_9065 * ((k : ℝ) * R) ^ 2 * Real.log (2 * (Hn + NumberField.house (u : L)) * ((k : ℝ) * R + 1)) := by
  have h1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
  have h_step_4725 : ∀ v, aux_sym_9587 v 0 0 * u + aux_sym_9587 v 0 1 * 1 ≠ 0 := fun v => by simpa using hoff v
  set E := matrixDetDef_37 w aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz hfin Hn h_step_38948 hH with hE
  have hF : aux_decl_476 nd z R s = E.aux_sym_347 ((u : L), 1) := by
    rw [eq_of_matrix_det_lem_86 (p := (u, 1)) w aux_sym_6395 hap isCoprime_one_right h_step_4725 hnd z hz (by simpa [h1] using hs)]
    simp only [h1]
    rfl
  have h_step_17753 : E.aux_sym_10349 ((u : L), 1) := by
    have h := of_matrix_det_lem_11 (p := (u, 1)) w aux_sym_6395 hap isCoprime_one_right h_step_4725 (fun v => z (nd v)) R hz
    simp only [h1] at h
    exact h
  have e1 : (E.aux_sym_5734 : ℝ) = k * R := eq_of_matrix_det_lem_13 w aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have aux_sym_7858 : (∑ v, w.aux_decl_136 (E.z v)) = ∑ v, w.aux_decl_136 (z (nd v)) := rfl
  rw [hF]
  refine (((w.fld_2853.aux_sym_6848 E).1 u h_step_17753).2).trans (le_of_eq ?_)
  rw [e1, e2, aux_sym_7858]

end aux_sym_9833.Field.AuxNs305
