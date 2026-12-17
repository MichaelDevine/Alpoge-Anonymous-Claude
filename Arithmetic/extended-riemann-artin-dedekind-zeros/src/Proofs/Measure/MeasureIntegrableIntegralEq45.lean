module

public import Proofs.Measure.MeasurableMeasureIntegrable129
public import Proofs.Matrix.MatrixDetRingHomEq23
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Ideal.IdealRingHom2
public import Proofs.Measure.MeasurePolyMatrixEq15
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.Measure.MeasureIntegrableIntegralEq64
public import Proofs.Measure.MeasurableMeasureIntegrable89
public import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

theorem eq_of_matrix_lem_107 {K : Type} [CommRing K] {M : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A : M.Sub ι) (L : M.Sub κ) :
    aux_sym_3844.aux_sym_6360 (A ⊓ L.aux_sym_254 t) = aux_sym_3844.aux_sym_6360 A - aux_sym_3844.aux_sym_6360 (A.map t) + aux_sym_3844.aux_sym_6360 (A.map t ⊓ L) := by
  have h1 := aux_sym_3844.eq_of_matrix_lem_354 t (A ⊓ L.aux_sym_254 t)
  have h2 := aux_sym_3844.eq_of_matrix_lem_354 t A
  rw [AuxStruct26.Sub.eq_of_matrix_lem_378] at h1
  have h3 : A ⊓ L.aux_sym_254 t ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ = A ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ := by
    rw [inf_assoc, inf_eq_right.2 (AuxStruct26.Sub.aux_lem_427 t bot_le)]
  rw [h3] at h1
  linarith

theorem le_of_matrix_det_lem_34 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (𝔟 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (q e : ℕ) : (𝔟.b e).map (matrixDef_76 g q e) ≤ 𝔟.aux_sym_3864 g q := by
  have hF : IsUnit (matrixDef_277 g e).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_22 hg e)
  have h1 : (matrixDef_277 g e)⁻¹ * matrixDef_277 g e = 1 := Matrix.nonsing_inv_mul _ hF
  have h2 : matrixDef_277 g e * (matrixDef_277 g e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  unfold matrixDef_76
  rw [← AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.eq_of_matrix_lem_882 h1 h2]
  exact le_iSup (fun e => ((𝔟.b e).aux_sym_254 (matrixDef_277 g e)).map (trunc K q e)) e

theorem det_ne_zero_of_matrix_lem_20 {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  rw [hg, map_one] at h
  rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
  exact one_ne_zero

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem le_of_matrix_lem_202 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A : M.Sub κ)
    (L : M.Sub κ') : Z.red (A ⊓ L.aux_sym_254 (toF t)) ≤ Z.red A ⊓ (Z.red L).aux_sym_254 (t.map ι) := by
  refine le_inf (Z.red.mono inf_le_left) ((AuxStruct26.Sub.of_matrix_lem _).le_iff_le.1 ?_)
  refine (Z.aux_sym_8319 t _).trans (Z.red.mono ?_)
  exact (AuxStruct26.Sub.aux_lem_91 _ inf_le_right).trans ((AuxStruct26.Sub.of_matrix_lem _).l_u_le L)

theorem le_of_matrix_det_lem_36 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (aux_sym_7243 P)} (hgx : g.map ι = aux_sym_439 x) {z : M.F} {n : ℕ} (hz : AuxNs2652 z n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    𝔟.matrixDef_241 (toF g) z n ≤ (Z.auxDef_10034 𝔟).matrixDef_241 (aux_sym_439 x) (Z.auxDef_6224 z) n + Z.aux_sym_61 𝔟 x q := by
  have h_step_23571 := det_ne_zero_of_matrix_lem_20 (𝔽 := 𝔽) hg
  obtain ⟨-, hrk, -, -⟩ := Z.aux_le_lem_5633 h
  have hL : Z.red (aux_sym_640 z n) = aux_sym_640 (Z.auxDef_6224 z) n := (Z.aux_eq_lem_6673 z n).symm
  have key : ∀ e, aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_3864 (toF g) (2 * n) ⊓ aux_sym_640 z n) ≤
      aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_3864 (toF g) (2 * n)) +
        aux_sym_3844.aux_sym_6360 (M := R) ((Z.auxDef_10034 𝔟).aux_sym_3864 (aux_sym_439 x) (2 * n) ⊓ aux_sym_640 (Z.auxDef_6224 z) n) -
        aux_sym_3844.aux_sym_6360 (M := R) ((Z.auxDef_9907 𝔟 e).map (matrixDef_76 (aux_sym_439 x) (2 * n) e)) := by
    intro e
    set t : Matrix (Fin (2 * n)) (Fin e) O := trunc O (2 * n) e * matrixDef_277 g.adjugate e with ht
    have hj : matrixDef_76 (toF (𝔽 := 𝔽) g) (2 * n) e = toF t := matrix_eq_of_det_lem_3 hg (2 * n) e
    have h_step_13812 : matrixDef_76 (aux_sym_439 x) (2 * n) e = t.map ι := by
      rw [← hgx]; exact matrix_eq_of_det_ring_hom_lem_2 ι hg (2 * n) e
    have e1 := eq_of_matrix_lem_107 (toF (𝔽 := 𝔽) t) (𝔟.b e) (aux_sym_640 z n)
    have e2 : aux_sym_3844.aux_sym_6360 (𝔟.b e ⊓ (aux_sym_640 z n).aux_sym_254 (toF t)) ≤
        aux_sym_3844.aux_sym_6360 (M := R) (Z.red (𝔟.b e) ⊓ (aux_sym_640 (Z.auxDef_6224 z) n).aux_sym_254 (t.map ι)) := by
      rw [← Z.aux_sym_9838 (𝔟.b e ⊓ (aux_sym_640 z n).aux_sym_254 (toF t)), ← hL]
      exact aux_sym_3844.aux_le_lem_1915 (Z.le_of_matrix_lem_202 t _ _)
    have aux_sym_7858 := eq_of_matrix_lem_107 (t.map ι) (Z.red (𝔟.b e)) (aux_sym_640 (Z.auxDef_6224 z) n)
    have hsub : (Z.red (𝔟.b e)).map (t.map ι) ≤ (Z.auxDef_10034 𝔟).aux_sym_3864 (aux_sym_439 x) (2 * n) := by
      rw [← h_step_13812]
      exact (le_iSup (fun e => (Z.auxDef_9907 𝔟 e).map (matrixDef_76 (aux_sym_439 x) (2 * n) e)) e).trans
        (Z.aux_le_lem_9788 h x (2 * n))
    have aux_sym_755 : aux_sym_3844.aux_sym_6360 (M := R) ((Z.red (𝔟.b e)).map (t.map ι) ⊓ aux_sym_640 (Z.auxDef_6224 z) n) ≤
        aux_sym_3844.aux_sym_6360 (M := R) ((Z.auxDef_10034 𝔟).aux_sym_3864 (aux_sym_439 x) (2 * n) ⊓ aux_sym_640 (Z.auxDef_6224 z) n) :=
      aux_sym_3844.aux_le_lem_1915 (inf_le_inf_right _ hsub)
    have aux_sym_6595 := Z.aux_sym_9838 (𝔟.b e)
    have hX : (𝔟.b e).map (toF t) ≤ 𝔟.aux_sym_3864 (toF g) (2 * n) := by
      rw [← hj]; exact le_of_matrix_det_lem_34 𝔟 h_step_23571 (2 * n) e
    have hm := aux_sym_3844.aux_eq_lem_14465 ((𝔟.b e).map (toF t)) (𝔟.aux_sym_3864 (toF g) (2 * n) ⊓ aux_sym_640 z n)
    have h7 : (𝔟.b e).map (toF t) ⊓ (𝔟.aux_sym_3864 (toF g) (2 * n) ⊓ aux_sym_640 z n) =
        (𝔟.b e).map (toF t) ⊓ aux_sym_640 z n := by
      rw [← inf_assoc, inf_eq_left.2 hX]
    have h_step_21241 : aux_sym_3844.aux_sym_6360 ((𝔟.b e).map (toF t) ⊔ (𝔟.aux_sym_3864 (toF g) (2 * n) ⊓ aux_sym_640 z n)) ≤
        aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_3864 (toF g) (2 * n)) := aux_sym_3844.aux_le_lem_1915 (sup_le hX inf_le_left)
    rw [h7] at hm
    show _ ≤ _ - aux_sym_3844.aux_sym_6360 (M := R) ((Z.red (𝔟.b e)).map (matrixDef_76 (aux_sym_439 x) (2 * n) e))
    rw [h_step_13812]
    linarith
  have hlim := (Z.tendsto_nhds_lem_156 𝔟 x (2 * n)).const_sub
    (aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_3864 (toF g) (2 * n)) +
      aux_sym_3844.aux_sym_6360 (M := R) ((Z.auxDef_10034 𝔟).aux_sym_3864 (aux_sym_439 x) (2 * n) ⊓ aux_sym_640 (Z.auxDef_6224 z) n))
  have aux_sym_5952 := ge_of_tendsto' hlim key
  have h_step_24806 := AuxNs4727.aux_eq_lem_8157 𝔟 h_step_23571 (2 * n)
  have hom : Z.aux_sym_61 𝔟 x (2 * n) ≤ Z.aux_sym_61 𝔟 x q := Z.aux_mono_lem_2 h x hq
  unfold AuxNs4727.matrixDef_241
  unfold aux_sym_61 at hom
  rw [hrk]
  unfold aux_sym_61
  push_cast at h_step_24806 hom ⊢
  linarith

theorem le_of_matrix_det_lem_28 (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (aux_sym_7243 P)} (hgx : g.map ι = aux_sym_439 x) {z : M.F} {n : ℕ} (hz : AuxNs2652 z n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.matrixDef_241 (toF g) z n ≤ (Z.auxDef_5548 c).matrixDef_241 (aux_sym_439 x) (Z.auxDef_6224 z) n + Z.aux_sym_83 c x q := by
  have h_step_23571 := det_ne_zero_of_matrix_lem_20 (𝔽 := 𝔽) hg
  have hdx : (aux_sym_439 x).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  have hz' := Z.aux_lem_19919 hz
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).matrixDef_241 (toF g) z n - if a < 0 then z.aux_sym_181 else 0 :=
    AuxNs784.integrable_lem_91 c (fun 𝔟 => 𝔟.matrixDef_241 (toF g) z n)
      (by rw [AuxNs784.eq_of_matrix_det_lem_94 h_step_23571 hz, AuxNs6445.aux_eq_zero_lem_1174])
      (by rw [AuxNs784.eq_of_matrix_det_lem_94 h_step_23571 hz, aux_sym_6440.aux_eq_lem_4633])
  have hG : MeasureTheory.Integrable fun a =>
      ((Z.auxDef_5548 c).step a).matrixDef_241 (aux_sym_439 x) (Z.auxDef_6224 z) n - if a < 0 then (Z.auxDef_6224 z).aux_sym_181 else 0 :=
    AuxNs784.integrable_lem_91 (Z.auxDef_5548 c) (fun 𝔟 => 𝔟.matrixDef_241 (aux_sym_439 x) (Z.auxDef_6224 z) n)
      (by rw [AuxNs784.eq_of_matrix_det_lem_94 hdx hz', AuxNs6445.aux_eq_zero_lem_1174])
      (by rw [AuxNs784.eq_of_matrix_det_lem_94 hdx hz', aux_sym_6440.aux_eq_lem_4633])
  have hO := Z.measure_integrable_lem_4 c x q
  have hm : (Z.auxDef_6224 z).aux_sym_181 = z.aux_sym_181 := (Z.aux_eq_lem_3563 z).1
  have aux_sym_2202 : ∀ a, ((c.step a).matrixDef_241 (toF g) z n - if a < 0 then z.aux_sym_181 else 0) ≤
      (((Z.auxDef_5548 c).step a).matrixDef_241 (aux_sym_439 x) (Z.auxDef_6224 z) n - if a < 0 then (Z.auxDef_6224 z).aux_sym_181 else 0) +
        Z.aux_sym_61 (c.step a) x q := by
    intro a
    have hs := Z.le_of_matrix_det_lem_36 (c.deg a) hg hgx hz hq
    have hst : (Z.auxDef_5548 c).step a = Z.auxDef_10034 (c.step a) := rfl
    rw [hst, hm]
    split_ifs <;> linarith
  calc c.matrixDef_241 (toF g) z n = ∫ a, ((c.step a).matrixDef_241 (toF g) z n - if a < 0 then z.aux_sym_181 else 0) := rfl
    _ ≤ ∫ a, ((((Z.auxDef_5548 c).step a).matrixDef_241 (aux_sym_439 x) (Z.auxDef_6224 z) n -
          if a < 0 then (Z.auxDef_6224 z).aux_sym_181 else 0) + Z.aux_sym_61 (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) aux_sym_2202
    _ = (Z.auxDef_5548 c).matrixDef_241 (aux_sym_439 x) (Z.auxDef_6224 z) n + Z.aux_sym_83 c x q := by
        rw [MeasureTheory.integral_add hG hO]; rfl

end aux_sym_5890

end aux_sym_9833.Field
