module
public import Proofs.Measure.MeasureGaloisNumberField358
public import Proofs.Measure.MeasureGaloisNumberFieldEq150
public import Proofs.Matrix.MatrixIdealRingHomEq2
public import Proofs.Galois.GaloisNumberFieldMatrix30
public import Proofs.Galois.GaloisNumberFieldMatrixLe17
public import Proofs.Galois.GaloisNumberFieldMatrix36
public import Proofs.Polynomial.PolyMatrixFinset17
public import Proofs.Measure.MeasureMatrixSubmoduleIff2
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Proofs.Polynomial.PolyMatrixDetEq25
public import Proofs.Polynomial.PolySubmoduleFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field.AuxNs4978.AuxNs1161.AuxNs3653
open aux_sym_4249 aux_sym_10020 AuxNs355

namespace AuxNs3297

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

def matrixProdDef {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, aux_sym_10033.polyMatrixDef_9 (aux_sym_9587 v) 0 ^ (2 * R v)

theorem eq_of_matrix_ring_hom_lem_32 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) :
    (aux_sym_10033.polyMatrixDef_9 g 0).map φ = aux_sym_10033.polyMatrixDef_9 (g.map φ) 0 := by
  simp [aux_sym_10033.polyMatrixDef_9, Matrix.map_apply]

theorem aux_eq_lem_7995 {k : ℕ} (E : h.AuxNs4061 k) (e e' : ℕ) :
    aux_sym_10033.polyMatrixCoeffDef_3 E.aux_sym_6066 e e' = toF (aux_sym_10033.polyMatrixCoeffDef_3 (matrixProdDef E.aux_sym_9587 E.R) e e') := by
  show _ = (aux_sym_10033.polyMatrixCoeffDef_3 (matrixProdDef E.aux_sym_9587 E.R) e e').map (algebraMap (𝓞 L) L)
  rw [aux_sym_10033.eq_of_poly_ring_hom_lem_10]
  congr 1
  simp only [aux_sym_10033.AuxStruct29.aux_sym_6066, matrixProdDef, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v, eq_of_matrix_ring_hom_lem_32]

theorem aux_eq_lem_3811 {k : ℕ} (E : h.AuxNs4061 k) (q : aux_sym_360 L) (E' : aux_sym_10033.AuxStruct29 (h.A.res q.1.P).M k)
    (hE : E.AuxNs3959 q E') (e e' : ℕ) :
    (aux_sym_10033.polyMatrixCoeffDef_3 (matrixProdDef E.aux_sym_9587 E.R) e e').map q.1.ι = aux_sym_10033.polyMatrixCoeffDef_3 E'.aux_sym_6066 e e' := by
  obtain ⟨hg, -, hR⟩ := hE
  rw [aux_sym_10033.eq_of_poly_ring_hom_lem_10]
  congr 1
  simp only [aux_sym_10033.AuxStruct29.aux_sym_6066, matrixProdDef, Polynomial.map_prod, Polynomial.map_pow, hR]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hg v, eq_of_matrix_ring_hom_lem_32]

theorem matrix_eq_lem_27 {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (toF (toAuxStruct4 t : Matrix κ' κ (𝓞 L)) : Matrix κ' κ L) = aux_sym_9362 L t := by
  ext i j
  simp [toF, toAuxStruct4, aux_sym_9362]

theorem matrix_eq_of_ring_hom_lem_2 {P : Nat.Primes} (ι : 𝓞 L →+* aux_sym_7243 P) {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (toAuxStruct4 t : Matrix κ' κ (𝓞 L)).map ι = aux_sym_9362 (aux_sym_7243 P) t := by
  ext i j
  simp [toAuxStruct4, aux_sym_9362]

theorem aux_le_lem_7244 {k : ℕ} (E : h.AuxNs4061 k) (q : aux_sym_360 L) (E' : aux_sym_10033.AuxStruct29 (h.A.res q.1.P).M k)
    (hE : E.AuxNs3959 q E') (e : ℕ) (J : Type) [Fintype J] [DecidableEq J] :
    (h.res q).red (AuxStruct26.Sub.aux_decl_151 fun _ : J => E.aux_decl_973 e) ≤ AuxStruct26.Sub.aux_decl_151 fun _ : J => E'.aux_decl_973 e := by
  rw [AuxStruct26.Sub.aux_eq_lem_78, AuxStruct26.Sub.aux_eq_lem_78]
  refine Finset.le_inf fun j _ => ?_
  have h1 : (h.res q).red (Finset.univ.inf fun j : J => (E.aux_decl_973 e).aux_sym_254 (aux_sym_10991 L fun i : Fin e => (i, j))) ≤
      (h.res q).red ((E.aux_decl_973 e).aux_sym_254 (aux_sym_10991 L fun i : Fin e => (i, j))) :=
    (h.res q).red.monotone (Finset.inf_le (Finset.mem_univ j))
  have h2 : (aux_sym_10991 L fun i : Fin e => (i, j)) = toF (aux_sym_10991 (𝓞 L) fun i : Fin e => (i, j)) := by
    rw [toF, aux_sym_10754]
  rw [h2] at h1
  refine h1.trans (((h.res q).le_of_matrix_lem_131 _ _).trans ?_)
  rw [aux_sym_10754]
  exact AuxStruct26.Sub.aux_lem_427 _ (h.aux_le_lem_9334 E q E' hE e)

theorem aux_lem_26930 {k : ℕ} (E : h.AuxNs4061 k) (e : ℕ) : h.W.AuxNs457 (E.aux_decl_973 e) := by
  unfold aux_sym_10033.AuxStruct29.aux_decl_973
  exact aux_sym_10033.AuxNs2650.i_inf_lem_4 fun v =>
    AuxStruct26.AuxNs457.map _ (aux_sym_10033.AuxNs4932.aux_lem_25029 fun _ => (E.fin v).2 _)

theorem matrix_le_lem_18 {k : ℕ} (E : h.AuxNs4061 k) (e : ℕ) (he : e ≤ 2 * E.aux_sym_5734) (q : aux_sym_360 L)
    (E' : aux_sym_10033.AuxStruct29 (h.A.res q.1.P).M k) (hE : E.AuxNs3959 q E')
    (hfin : (h.aux_sym_7739 q).aux_sym_358 (toAuxStruct4 (AuxNs2280.aux_sym_595 e (e + 2 * E.aux_sym_5734)) : Matrix _ _ (𝓞 L))
      (AuxStruct26.Sub.aux_decl_151 fun _ : Fin (e + 2 * E.aux_sym_5734 - e + 1) => E.aux_decl_973 e) ≠ ∞) :
    AuxStruct315.rel ((h.res q).red (E.aux_sym_10797 e e)) (E'.aux_sym_10797 e e) ≤
      ((h.aux_sym_7739 q).aux_sym_358 (toAuxStruct4 (AuxNs2280.aux_sym_595 e (e + 2 * E.aux_sym_5734)) : Matrix _ _ (𝓞 L))
        (AuxStruct26.Sub.aux_decl_151 fun _ : Fin (e + 2 * E.aux_sym_5734 - e + 1) => E.aux_decl_973 e)).toReal := by
  have h_step_10213 : E'.aux_sym_5734 = E.aux_sym_5734 := by
    show ∑ v, E'.R v = ∑ v, E.R v
    rw [hE.2.2]
  have hm : min e (2 * E.aux_sym_5734 + 1) = e := by omega
  have hF : E.aux_sym_10797 e e = (E.aux_decl_813 e (e + 2 * E.aux_sym_5734)).aux_sym_254 (aux_sym_10033.polyMatrixCoeffDef_3 E.aux_sym_6066 e (e + 2 * E.aux_sym_5734)) := by
    unfold aux_sym_10033.AuxStruct29.aux_sym_10797
    rw [hm]
  have hF' : E'.aux_sym_10797 e e = (E'.aux_decl_813 e (e + 2 * E.aux_sym_5734)).aux_sym_254 (aux_sym_10033.polyMatrixCoeffDef_3 E'.aux_sym_6066 e (e + 2 * E.aux_sym_5734)) := by
    unfold aux_sym_10033.AuxStruct29.aux_sym_10797
    rw [h_step_10213, hm]
  have aux_sym_5952 : E.aux_decl_813 e (e + 2 * E.aux_sym_5734) = (AuxStruct26.Sub.aux_decl_151 fun _ : Fin (e + 2 * E.aux_sym_5734 - e + 1) => E.aux_decl_973 e).map
      (toF (toAuxStruct4 (AuxNs2280.aux_sym_595 e (e + 2 * E.aux_sym_5734)) : Matrix _ _ (𝓞 L))) := by
    rw [AuxNs2280.aux_eq_lem_3329, matrix_eq_lem_27]
  have s1 : (h.res q).red (E.aux_sym_10797 e e) ≤
      ((h.res q).red (E.aux_decl_813 e (e + 2 * E.aux_sym_5734))).aux_sym_254 (aux_sym_10033.polyMatrixCoeffDef_3 E'.aux_sym_6066 e (e + 2 * E.aux_sym_5734)) := by
    rw [hF, aux_eq_lem_7995, ← aux_eq_lem_3811 h E q E' hE]
    exact (h.res q).le_of_matrix_lem_131 _ _
  have s2 : AuxStruct315.rel ((h.res q).red (E.aux_sym_10797 e e)) (E'.aux_sym_10797 e e) ≤
      AuxStruct315.rel ((h.res q).red (E.aux_decl_813 e (e + 2 * E.aux_sym_5734))) (E'.aux_decl_813 e (e + 2 * E.aux_sym_5734)) := by
    rw [hF']
    refine (AuxStruct315.aux_le_lem_5168 s1 _).trans ?_
    have := AuxStruct318.le_of_matrix_lem_122 _ (aux_sym_10033.polyMatrixCoeffDef_3 E'.aux_sym_6066 e (e + 2 * E.aux_sym_5734))
      ((h.res q).red (E.aux_decl_813 e (e + 2 * E.aux_sym_5734))) (E'.aux_decl_813 e (e + 2 * E.aux_sym_5734))
    rw [← aux_sym_3844.aux_eq_lem_6490, ← aux_sym_3844.aux_eq_lem_6490]
    exact ENNReal.toReal_mono (aux_sym_3844.aux_ne_lem_71 _ _) this
  have aux_sym_7098 : ((h.res q).red (AuxStruct26.Sub.aux_decl_151 fun _ : Fin (e + 2 * E.aux_sym_5734 - e + 1) => E.aux_decl_973 e)).map
      ((toAuxStruct4 (AuxNs2280.aux_sym_595 e (e + 2 * E.aux_sym_5734)) : Matrix _ _ (𝓞 L)).map q.1.ι) ≤ E'.aux_decl_813 e (e + 2 * E.aux_sym_5734) := by
    rw [AuxNs2280.aux_eq_lem_3329, matrix_eq_of_ring_hom_lem_2]
    exact AuxStruct26.Sub.aux_lem_91 _ (aux_le_lem_7244 h E q E' hE e _)
  have aux_sym_9858 := (h.res q).matrix_fld_20 (toAuxStruct4 (AuxNs2280.aux_sym_595 e (e + 2 * E.aux_sym_5734)) : Matrix _ _ (𝓞 L))
    (AuxStruct26.Sub.aux_decl_151 fun _ : Fin (e + 2 * E.aux_sym_5734 - e + 1) => E.aux_decl_973 e)
  refine s2.trans ((AuxStruct315.aux_le_lem_9646 _ aux_sym_7098).trans ?_)
  rw [← aux_sym_3844.aux_eq_lem_6490, aux_sym_5952]
  exact ENNReal.toReal_mono hfin aux_sym_9858

end AuxNs3297

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

open AuxNs3297 in
theorem finset_sum_le_lem_49 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.AuxNs4061 k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.aux_sym_5734 →
    ∃ g : aux_sym_360 L → ℝ, (∀ q, 0 ≤ g q) ∧ (∀ s : Finset (aux_sym_360 L), ∑ q ∈ s, g q * h.logCardDef_9 q ≤ logSumDef_30 h c E 1) ∧
      ∀ (q : aux_sym_360 L) (E' : aux_sym_10033.AuxStruct29 (h.A.res q.1.P).M k), E.AuxNs3959 q E' →
        AuxStruct315.rel ((h.res q).red (E.aux_sym_10797 e e)) (E'.aux_sym_10797 e e) ≤ g q := by
  obtain ⟨c, hc, aux_sym_6589⟩ := matrix_card_le_lem_5 h
  refine ⟨c, hc, fun {k} E e he1 aux_sym_5187 => ?_⟩
  have hX : h.W.AuxNs457 (AuxStruct26.Sub.aux_decl_151 fun _ : Fin (e + 2 * E.aux_sym_5734 - e + 1) => E.aux_decl_973 e) :=
    aux_lem_31152 h _ fun _ => aux_lem_26930 h E e
  obtain ⟨hfin, hsum⟩ := sum_le_lem_130 h (toAuxStruct4 (AuxNs2280.aux_sym_595 e (e + 2 * E.aux_sym_5734)) : Matrix _ _ (𝓞 L)) _ hX
  exact ⟨fun q => _, fun q => ENNReal.toReal_nonneg, fun s => (hsum s).trans (aux_sym_6589 E e he1 aux_sym_5187),
    fun q E' hE => matrix_le_lem_18 h E e aux_sym_5187 q E' hE (hfin q)⟩

end aux_sym_9833.Field.AuxNs4978.AuxNs1161.AuxNs3653
