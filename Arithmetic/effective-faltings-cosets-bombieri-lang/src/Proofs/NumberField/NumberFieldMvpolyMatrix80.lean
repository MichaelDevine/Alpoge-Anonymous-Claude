module
public import Proofs.NumberField.NumberFieldDerivationMvpoly32
public import Proofs.MvPolynomial.MvpolyMatrixDet135
public import Proofs.MvPolynomial.MvpolyMatrixDet143
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly94
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs7
public import Proofs.General.AuxLemmas951
public import Proofs.MvPolynomial.MvpolyAlgHomOptionEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq42

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5524
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem option_aeval_of_mvpoly_lem_8 {k : Type} [Field k] {r : ℕ} (θ : k) {ι : Type}
    (aux_sym_10735 : Fin (r + 1) → ι) (h_step_10021 : ι) {L : Type} [CommRing L] [Algebra k L] (y : ι → L)
    (hy : y h_step_10021 = algebraMap k L θ) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval y (rename (fun o : Option (Fin (r + 1)) => o.elim h_step_10021 aux_sym_10735) q) =
      aeval (y ∘ aux_sym_10735) (aux_sym_9076 θ q) := by
  rw [aeval_rename,
    aeval_eq_of_mvpoly_alg_hom_lem_7 θ q (y ∘ fun o : Option (Fin (r + 1)) => o.elim h_step_10021 aux_sym_10735) hy]
  rfl

private theorem aux_le_lem_1499 {m n : ℕ} (hn : n ≤ m) :
    n * (3 * m + 4 * (m + 1) ^ 2 + n) ≤ aux_sym_7037.auxDef_9762 m := by
  calc n * (3 * m + 4 * (m + 1) ^ 2 + n) ≤ m * (3 * m + 4 * (m + 1) ^ 2 + m) := by gcongr
    _ ≤ (m + 2) ^ 4 := by nlinarith [Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
    _ ≤ aux_sym_7037.auxDef_9762 m := by
      unfold aux_sym_7037.auxDef_9762
      apply Nat.pow_le_pow_right (by omega)
      calc 4 = 2 ^ 2 := rfl
        _ ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem mvpoly_localization_eq_of_number_field_lem {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {h_step_17734 : Type} [Fintype h_step_17734] {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ)
    (hD : AuxNs4373 g θ ρ ω) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) {ι : Type} [Fintype ι] (T : Finset ι) (x : ι → F) (m : ℕ)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (aux_sym_10735 : Fin (r + 1) → ι) (h_step_10021 : ι)
    (hxc : ∀ l, x (aux_sym_10735 l) = z l) (h_step_15263 : x h_step_10021 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_step_9057 : w h_step_10021 = algebraMap F (MvPowerSeries T F) (x h_step_10021))
    (Z : AuxNs455 k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_step_3807 : Z.o = o) (h_step_36913 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (aux_sym_10735 l)))
    (h_step_3931 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (aux_sym_4818 : MvPolynomial ι ℤ) (N : T → ι → MvPolynomial ι ℤ)
    (hN : ∀ t j, aux_sym_388 (4 * (m + 1) ^ 2) (N t j))
    (hDN : ∀ t j, aeval w aux_sym_4818 * MvPowerSeries.pderiv t (w j) = aeval w (N t j)) :
    ∃ P : (Fin Z.n → Fin ω.g) → MvPolynomial ι ℤ, (∀ I, aux_sym_388 (aux_sym_7037.auxDef_9762 m) (P I)) ∧
      (∀ I, e (Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω a (Z.D i)) I) *
          algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w aux_sym_4818) ^ Z.n =
        algebraMap _ _ (aeval w (P I))) ∧
      ∀ I, aeval x (P I) = aeval x aux_sym_4818 ^ Z.n * mvpolyMatrixDetDef_38 ω z o (mvpolyFinsetDef_14 w) aux_sym_10735 ν I := by
  classical
  have h_step_47391 := hD.aux_le_lem_9187
  choose q hqb hq using hD.aux_eq_lem_12386
  have h_step_17090 : w h_step_10021 = algebraMap k (MvPowerSeries T F) θ := by
    rw [h_step_9057, h_step_15263, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    rfl
  have h_step_19795 : ∀ a l, aeval w (rename (fun o' : Option (Fin (r + 1)) => o'.elim h_step_10021 aux_sym_10735) (q a o l)) =
      aeval (fun l' => w (aux_sym_10735 l')) (ω.c a o l) := fun a l => by
    have h := option_aeval_of_mvpoly_lem_8 θ aux_sym_10735 h_step_10021 w h_step_17090 (q a o l)
    rw [hq] at h
    convert h using 3 <;> first | exact Subsingleton.elim _ _ | rfl
  have hcx : ∀ a l, aeval x (rename (fun o' : Option (Fin (r + 1)) => o'.elim h_step_10021 aux_sym_10735) (q a o l)) =
      aeval z (ω.c a o l) := fun a l => by
    rw [option_aeval_of_mvpoly_lem_8 θ aux_sym_10735 h_step_10021 x h_step_15263, hq, show x ∘ aux_sym_10735 = z from funext hxc]
  let Q : (Fin Z.n → Fin ω.g) → Matrix (Fin Z.n) (Fin Z.n) (MvPolynomial ι ℤ) := fun I =>
    Matrix.of fun i s => ∑ l,
      rename (fun o' : Option (Fin (r + 1)) => o'.elim h_step_10021 aux_sym_10735) (q (I i) o l) * N (ν s) (aux_sym_10735 l)
  refine ⟨fun I => (Q I).det, fun I => ?_, fun I => ?_, fun I => ?_⟩
  · have hn : Z.n ≤ m := by
      have h := Fintype.card_congr ν
      simp only [Fintype.card_fin, Fintype.card_coe] at h
      exact h ▸ (Finset.card_le_univ T).trans hcard
    have hentry : ∀ i s, aux_sym_388 (3 * m + 4 * (m + 1) ^ 2) (Q I i s) := by
      intro i s
      have hsum := aux_sym_388.aux_sym_39 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
        aux_sym_388.mul (aux_sym_388.mono hgm
          (aux_sym_388.rename (fun o' : Option (Fin (r + 1)) => o'.elim h_step_10021 aux_sym_10735) (hqb (I i) o l)))
          (hN (ν s) (aux_sym_10735 l))
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      exact aux_sym_388.mono (by omega) hsum
    have aux_sym_6395 := aux_sym_388.det (Q I) hentry
    rw [Fintype.card_fin] at aux_sym_6395
    exact aux_sym_388.mono (aux_le_lem_1499 hn) aux_sym_6395
  · set A := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    have hE : ∀ i s, A (aeval w aux_sym_4818) * e (Z.aux_sym_198 ω (I i) (Z.D s)) = A (aeval w (Q I i s)) := by
      intro i s
      rw [mvpoly_alg_hom_of_number_field_lem Z ω e (fun l => w (aux_sym_10735 l)) h_step_36913 ν h_step_3931, h_step_3807, ← map_mul]
      congr 1
      simp only [Q, Matrix.of_apply, map_sum, map_mul, Finset.mul_sum, h_step_19795]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hDN]
      ring
    have hs := Matrix.det_smul (e.mapMatrix (Matrix.of fun i s => Z.aux_sym_198 ω (I i) (Z.D s)))
      (A (aeval w aux_sym_4818))
    rw [Fintype.card_fin] at hs
    rw [show Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω a (Z.D i)) I =
        (Matrix.of fun i s => Z.aux_sym_198 ω (I i) (Z.D s)).det from rfl,
      AlgHom.map_det, mul_comm, ← hs,
      show A (aeval w (Q I).det) = ((A.comp (aeval w).toRingHom).mapMatrix (Q I)).det by
        rw [← RingHom.map_det]; rfl]
    congr 1
    ext i s
    exact hE i s
  · have hs := Matrix.det_smul
      (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * mvpolyFinsetDef_14 w (ν s) (aux_sym_10735 l)) (aeval x aux_sym_4818)
    rw [Fintype.card_fin] at hs
    rw [mvpolyMatrixDetDef_38, ← hs, AlgHom.map_det]
    congr 1
    ext i s
    simp only [Q, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply,
      map_sum, map_mul, smul_eq_mul, Finset.mul_sum, hcx]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← aeval_eq_of_mvpoly_finset_lem x w hw0 aux_sym_4818 _ (ν s) (aux_sym_10735 l) (hDN _ _)]
    ring

end AuxNs3019.AuxNs4389.AuxNs5524
