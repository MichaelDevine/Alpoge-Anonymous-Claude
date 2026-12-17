module

public import Proofs.Measure.MeasureGaloisNumberField155
public import Proofs.Padic.PadicMatrixLocalRing
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.ZMod.ZmodPrimeNnrealEq11
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.Measure.MeasureZmodDistLe30
public import Proofs.Measure.MeasureSubgroupZmodEq
public import Proofs.Measure.MeasureGaloisNumberFieldEq60
import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs5805.aux_sym_2427

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_5656 {R : Type*} [CommRing R] {r : ℕ} (s : R) (y : Fin (r + 1) → R) :
    AuxNs829.aux_sym_8814 (-s) (AuxNs829.aux_sym_8814 s y) = y := by
  unfold AuxNs829.aux_sym_8814
  rw [Matrix.mulVec_mulVec, AuxNs829.aux_eq_lem_11843, neg_add_cancel, AuxNs829.aux_eq_lem_9915, Matrix.one_mulVec]

def auxDef_2782 {R : Type*} [CommRing R] {κ Λ : Type*} {r : ℕ} (s : R) :
    ((κ × Fin (r + 1)) × Λ → R) ≃ ((κ × Fin (r + 1)) × Λ → R) where
  toFun z x := AuxNs829.aux_sym_8814 s (fun l => z ((x.1.1, l), x.2)) x.1.2
  invFun z x := AuxNs829.aux_sym_8814 (-s) (fun l => z ((x.1.1, l), x.2)) x.1.2
  left_inv z := funext fun x => congrFun (aux_eq_lem_5656 s fun l => z ((x.1.1, l), x.2)) x.1.2
  right_inv z := funext fun x => by
    have h := congrFun (aux_eq_lem_5656 (-s) fun l => z ((x.1.1, l), x.2)) x.1.2
    rw [neg_neg] at h
    exact h

theorem alg_hom_card_le_of_zmod_lem (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (n : ℕ) {q : ℕ}
    (Z : aux_sym_1797 → aux_sym_8728 w.D q) (F₀ : aux_sym_1797 → w.D → ZMod ((P : ℕ) ^ n)) (Q : aux_sym_1797 → w.D → Fin (q / (P : ℕ) ^ n))
    (hX : ∀ j, aux_sym_297 (fun o => (((Z o j).val : ℕ) : ℤ) ≠
      (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q)
    (τ' : L ≃ₐ[ℚ] L) :
    aux_sym_297 (fun o => sumDef_37 (w.aux_decl_33 1) (fun τ : L ≃ₐ[ℚ] L =>
             (w.ring_hom_zmod_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) (F₀ o) τ' ≠
             w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 Z o)) ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q := by
  classical
  have hrd : ∀ a, w.aux_sym_3555 P n a = w.ring_hom_zmod_fld P hP n a := fun a => by rw [AuxNs1686.aux_sym_3555, dif_pos hP]; rfl
  have hsub : ∀ o, sumDef_37 (w.aux_decl_33 1) (fun τ : L ≃ₐ[ℚ] L =>
        (w.ring_hom_zmod_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) (F₀ o) τ' ≠
        w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 Z o) →
      ∃ j : w.D, (((Z o j).val : ℕ) : ℤ) ≠ (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ) := by
    intro o ho
    by_contra hc
    push_neg at hc
    apply ho
    have h_step_21084 : F₀ o = fun j => ((((Z o j).val : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
      funext j
      have h := congrArg (fun z : ℤ => (z : ZMod ((P : ℕ) ^ n))) (hc j)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val] at h
      rw [Int.cast_natCast]
      exact h.symm
    rw [h_step_21084, hrd]
    simp only [sumDef_37, AuxNs1686.algHomDef_175, aux_sym_9833.Field.aux_sym_1850, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm τ' (((Z o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
  calc _ ≤ aux_sym_297 (fun o => ∃ j : w.D, (((Z o j).val : ℕ) : ℤ) ≠
          (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) :=
        MeasureTheory.measureReal_mono (fun o ho => hsub o ho)
    _ ≤ ∑ j : w.D, aux_sym_297 (fun o => (((Z o j).val : ℕ) : ℤ) ≠
          (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) := MeasureGaloisNs73.sum_le_lem_240 _
    _ ≤ ∑ _j : w.D, (((P : ℕ) ^ n : ℕ) : ℝ) / q := Finset.sum_le_sum fun j _ => hX j
    _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

theorem zmod_dist_le_of_alg_hom_lem {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ]
    (hcard : (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q₂ : ℕ} [NeZero q₂]
    (h_step_34892 : aux_sym_6058 ω S n q₂) {P : Nat.Primes} (hP : P ∈ ω.S) (h_step_38524 : (n : ℝ) * Real.log P ≤ S)
    (Z : κ × Fin (r + 1) → aux_sym_1797 → aux_sym_8728 w.D q₂)
    (F₀ : κ × Fin (r + 1) → aux_sym_1797 → w.D → ZMod ((P : ℕ) ^ n))
    (Q : κ × Fin (r + 1) → aux_sym_1797 → w.D → Fin (q₂ / (P : ℕ) ^ n))
    {m : ℕ} [NeZero m] (U : κ × Fin (r + 1) → aux_sym_1797 → aux_sym_8728 w.D m)
    (h_step_7463 : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o))
    (hX : ∀ x j, aux_sym_297 (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂)
    (v : ℤ) (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ ν : κ × Fin (r + 1) × w.D, aux_sym_9833.AuxNs5949 n (A ν.1 ν.2.1)) (ϱ : ℝ≥0)
    (h_step_1873 : (ϱ : ℝ) ≤ S) (h_step_2350 : ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ)
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (hE : w.algHomZmodDef_5 P n (aux_sym_358 S) E fun ν => w.algHomDef_175 1 (Z ν)) :
    dist (w.aux_sym_345.aux_decl_413 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1))
      (algHomZmodNnrealDef w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ S ^ (-5 : ℝ) := by
  classical
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hPs : P ∈ w.aux_sym_5458 := hreg.2.1 hP
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · unfold algHomZmodNnrealDef aux_sym_9833.AuxNs1686.aux_decl_413 aux_sym_9833.AuxNs1686.aux_decl_194
    simp only [dif_neg h7]
    rw [AuxNs2796.eq_zero_of_finset_lem_6 (fun _ _ => rfl), AuxNs2796.eq_zero_of_finset_lem_6 (fun _ _ => rfl), dist_self]
    exact Real.rpow_nonneg hS0.le _
  haveI := (w.core P).dense
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h_step_15793 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis (w.aux_decl_33 1), NumberField.RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  let eq : (L ≃ₐ[ℚ] L) ≃ w.D := Fintype.equivOfCardEq h_step_15793
  let aux_sym_6104 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) := fun τ' =>
    (w.ring_hom_zmod_fld P hPs n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (sumDef_37 (w.aux_decl_33 1) aux_sym_6104) := w.alg_hom_bijective_lem hPs n
  let h_step_27860 : aux_sym_8728 w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) := Equiv.ofBijective _ hb
  let aux_sym_1183 : (κ × Fin (r + 1) → aux_sym_8728 w.D ((P : ℕ) ^ n)) ≃ ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    ((Equiv.piCongrRight fun _ => h_step_27860).trans (Equiv.curry _ _ _).symm).trans (auxDef_2782 (v : ZMod ((P : ℕ) ^ n)))
  let T1 : (κ × Fin (r + 1) → aux_sym_8728 w.D ((P : ℕ) ^ n)) ≃ ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    ((Equiv.piCongrRight fun _ => eq.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _).symm).trans
      (auxDef_2782 (v : ZMod ((P : ℕ) ^ n)))
  have hF0 : AuxNs2909 fun o x => F₀ x o := h_step_7463.aux_decl_90.aux_decl_90
  have hG : AuxNs2909 fun o => aux_sym_1183 (fun y => F₀ y o) := hF0.comp (aux_lem_18682 aux_sym_1183)
  have aux_sym_2568 : AuxNs2909 fun o => T1 (fun y => F₀ y o) := hF0.comp (aux_lem_18682 T1)
  have aux_sym_4735 : AuxNs2909 fun o (y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) => E y o := by convert hE.1
  have hX2 : AuxNs2909 fun o => auxDef_2782 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) :=
    aux_sym_4735.comp (aux_lem_18682 (auxDef_2782 (v : ZMod ((P : ℕ) ^ n))))
  have hA' : ∀ x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), aux_sym_9833.AuxNs5949 n (A x.1.1 x.1.2) :=
    fun x => hA (x.1.1, x.1.2, eq x.2)
  have h_step_11919 : ∀ x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ), A x.1.1 x.1.2 0 μ ≤ ϱ :=
    fun x μ _ => h_step_2350 (x.1.1, x.1.2, eq x.2) μ
  let e1 : κ × Fin (r + 1) × w.D ≃ (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) :=
    (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) eq.symm)
  have aux_sym_8919 := aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_17 w.aux_sym_345 P n e1 hA' (E := fun x o => T1 (fun y => F₀ y o) x) aux_sym_2568
  have hLHS : w.aux_sym_345.aux_decl_413 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1)
      (fun (ν : κ × Fin (r + 1) × w.D) o => AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1) =
      w.aux_sym_345.aux_decl_413 P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
        (fun x o => T1 (fun y => F₀ y o) x) := by
    refine Eq.trans ?_ aux_sym_8919
    congr 1
    funext ν o
    obtain ⟨k, i, j⟩ := ν
    show _ = AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (k, l) o (eq (eq.symm j))) i
    rw [Equiv.apply_symm_apply]
  have h_step_33604 : algHomZmodNnrealDef w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E =
      w.aux_sym_345.aux_decl_413 P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
        (fun x o => auxDef_2782 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) x) := rfl
  have h_step_14909 : ∀ F : aux_sym_1797 → (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n),
      w.aux_sym_345.aux_decl_413 P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2) (fun x o => F o x) =
        (w.aux_sym_345.core P).aux_decl_62 (aux_sym_9833.Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n (fun x => A x.1.1 x.1.2) F) := by
    intro F
    simp only [aux_sym_9833.AuxNs1686.aux_decl_413, aux_sym_9833.Cone.aux_decl_413, aux_sym_9833.eq_of_finset_lem_235]
    congr 1
    funext i
    simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7]
  have h_step_44587 := h_step_14909 fun o => T1 (fun y => F₀ y o)
  have h_step_21217 := h_step_14909 fun o => auxDef_2782 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o)
  beta_reduce at h_step_44587 h_step_21217
  rw [hLHS, h_step_33604, h_step_44587, h_step_21217, (w.aux_sym_345.core P).aux_lem_6748.dist_eq]
  let g : Matrix (L ≃ₐ[ℚ] L) (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ n)) := fun τ' τ'' => aux_sym_6104 τ' (w.aux_decl_33 1 (eq τ''))
  have h_step_13826 : ∀ y : aux_sym_8728 w.D ((P : ℕ) ^ n), Matrix.mulVec g (fun τ'' => y (eq τ'')) = h_step_27860 y := by
    intro y
    funext τ'
    simp only [Matrix.mulVec, dotProduct, g, h_step_27860, Equiv.ofBijective_apply, sumDef_37]
    exact (Finset.sum_congr rfl fun x _ => mul_comm _ _).trans
      (Equiv.sum_comp eq (fun j => y j * aux_sym_6104 τ' (w.aux_decl_33 1 j)))
  have hgu : IsUnit g := Matrix.mulVec_surjective_iff_isUnit.1 fun t =>
    ⟨fun τ'' => h_step_27860.symm t (eq τ''), by rw [h_step_13826 (h_step_27860.symm t), Equiv.apply_symm_apply]⟩
  have hgl := aux_sym_10207.AuxNs214.matrix_zmod_of_nnreal_lem (w.aux_sym_345.sys P h7) (b := fun k : κ × Fin (r + 1) => A k.1 k.2)
    (fun k => hA (k.1, k.2, eq 1)) hgu.unit aux_sym_2568
  have h_step_47354 : ∀ o (x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)),
      ∑ d, g x.2 d * T1 (fun y => F₀ y o) (x.1, d) = aux_sym_1183 (fun y => F₀ y o) x := by
    rintro o ⟨⟨k, i⟩, τ'⟩
    show ∑ d, g τ' d * AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (k, l) o (eq d)) i =
      AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => h_step_27860 (F₀ (k, l) o) τ') i
    simp only [AuxNs829.aux_sym_8814, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← h_step_13826 (F₀ (k, l) o)]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have h_step_25590 : aux_sym_9833.Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
      (fun o => T1 (fun y => F₀ y o)) =
      aux_sym_9833.Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n (fun x => A x.1.1 x.1.2) (fun o => aux_sym_1183 (fun y => F₀ y o)) := by
    rw [← hgl, IsUnit.unit_spec]
    congr 1
    funext o x
    exact h_step_47354 o x
  rw [h_step_25590]
  refine (aux_sym_9833.Cone.dist_le_of_zmod_nnreal_lem_27 (w.aux_sym_345.sys P h7) hA' h_step_11919 hG hX2).trans ?_
  set u : ℝ := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hS0
  have hu1 : u ≤ 1 / 100 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have h_step_13458 : S * u = 1 := mul_inv_cancel₀ hS0.ne'
  have h_step_13495 : aux_sym_358 S = u ^ 20 := by simp only [aux_sym_9833.aux_sym_358, hu]
  have hd : (Fintype.card w.D : ℝ) ≤ S := AuxNs1686.AuxNs6363.aux_lem_451 w hreg
  have aux_sym_5010 : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
  have aux_sym_1714 : (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ u ^ 80 := by
    rw [div_le_iff₀ aux_sym_5010]
    calc (((P : ℕ) ^ n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ n * (S * u) ^ 80 := by
          rw [h_step_13458, one_pow, mul_one, Nat.cast_pow]
      _ = u ^ 80 * (((P : ℕ) : ℝ) ^ n * S ^ 80) := by ring
      _ ≤ u ^ 80 * q₂ := mul_le_mul_of_nonneg_left (h_step_34892 P hP) (by positivity)
  have hc0 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ + aux_sym_358 S ≤ 2 * u ^ 20 := by
    have h1 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ S * u ^ 80 := by
      rw [mul_div_assoc]; exact mul_le_mul hd aux_sym_1714 (by positivity) hS0.le
    have h2 : S * u ^ 80 ≤ u ^ 20 := by
      calc S * u ^ 80 = (S * u) * u ^ 79 := by ring
        _ = u ^ 79 := by rw [h_step_13458, one_mul]
        _ ≤ u ^ 20 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have aux_sym_10077 : ∀ y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L),
      aux_sym_297 (fun o => h_step_27860 (F₀ y.1 o) y.2 ≠ E y o) ≤
        (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ + aux_sym_358 S := by
    intro y
    have h1 := alg_hom_card_le_of_zmod_lem w hPs n (Z y.1) (F₀ y.1) (Q y.1) (hX y.1) y.2
    have h2 := hE.2 y.1 y.2
    calc aux_sym_297 (fun o => h_step_27860 (F₀ y.1 o) y.2 ≠ E y o)
        ≤ aux_sym_297 (fun o => h_step_27860 (F₀ y.1 o) y.2 ≠ w.aux_sym_3555 P n (y.2 • w.algHomDef_175 1 (Z y.1) o)) +
          aux_sym_297 (fun o => E (y.1, y.2) o ≠ w.aux_sym_3555 P n (y.2 • w.algHomDef_175 1 (Z y.1) o)) := by
          refine (MeasureTheory.measureReal_mono ?_).trans (MeasureTheory.measureReal_union_le _ _)
          intro o ho
          by_contra hc
          simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
          exact ho (hc.1.trans hc.2.symm)
      _ ≤ _ := add_le_add h1 h2
  have hp : aux_sym_297 (fun o => aux_sym_1183 (fun y => F₀ y o) - auxDef_2782 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) ≤
      2 * u ^ 19 := by
    have hsub : aux_sym_297 (fun o => aux_sym_1183 (fun y => F₀ y o) - auxDef_2782 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) ≤
        aux_sym_297 (fun o => ∃ y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), h_step_27860 (F₀ y.1 o) y.2 ≠ E y o) := by
      refine MeasureTheory.measureReal_mono ?_
      intro o ho
      by_contra hc
      simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
      apply ho
      rw [sub_eq_zero]
      exact congrArg (auxDef_2782 (v : ZMod ((P : ℕ) ^ n))) (funext hc)
    refine (hsub.trans (MeasureGaloisNs73.sum_le_lem_240 _)).trans ((Finset.sum_le_sum fun y _ => aux_sym_10077 y).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc _ ≤ S * (2 * u ^ 20) := mul_le_mul hcard hc0 (by rw [h_step_13495]; positivity) hS0.le
      _ = 2 * u ^ 19 * (S * u) := by ring
      _ = 2 * u ^ 19 := by rw [h_step_13458, mul_one]
  have hD : Loc fun o => aux_sym_1183 (fun y => F₀ y o) - auxDef_2782 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) :=
    (Loc.aux_sym_352 hG.1 hX2.1).comp fun z => z.1 - z.2
  have aux_sym_5417 : Real.log (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) : ℝ) ≤ S * S := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
    have h0 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    exact mul_le_mul hcard h_step_38524 h0 hS0.le
  have hp0 : 0 ≤ aux_sym_297 (fun o => aux_sym_1183 (fun y => F₀ y o) - auxDef_2782 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) := by
    unfold aux_sym_297; exact measureReal_nonneg
  have h_step_12862 : 2 * u ^ 19 ≤ u ^ 18 := by
    have e : 2 * u ^ 19 = (2 * u) * u ^ 18 := by ring
    rw [e]; exact mul_le_of_le_one_left (by positivity) (by linarith)
  have h_step_24100 : Real.binEntropy (aux_sym_297 fun o => aux_sym_1183 (fun y => F₀ y o) - auxDef_2782 (v : ZMod ((P : ℕ) ^ n))
      (fun y => E y o) ≠ 0) ≤ 3 * u ^ 13 := by
    refine (aux_le_lem_4596 hp0
      (hp.trans (h_step_12862.trans (pow_le_one₀ hu0.le (by linarith))))).trans ?_
    have h1 := Real.rpow_le_rpow hp0 (hp.trans h_step_12862) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h2 : (u ^ 18) ^ ((3 : ℝ) / 4) ≤ u ^ 13 := by
      rw [← Real.rpow_natCast u 18, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast u 13]
      exact Real.rpow_le_rpow_of_exponent_ge hu0 (by linarith) (by norm_num)
    linarith
  have h_step_53716 : H (fun o => aux_sym_1183 (fun y => F₀ y o) - auxDef_2782 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o)) ≤
      (u ^ 6 / 4) ^ 2 := by
    have hH := log_card_le_lem_33 hD 0
    have aux_sym_7039 := mul_le_mul hp aux_sym_5417 (Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)) (by positivity)
    have h_step_37892 : 2 * u ^ 19 * (S * S) = 2 * u ^ 17 := by
      calc 2 * u ^ 19 * (S * S) = 2 * u ^ 17 * ((S * u) * (S * u)) := by ring
        _ = 2 * u ^ 17 := by rw [h_step_13458]; ring
    have h_step_16774 : u ^ 17 ≤ u ^ 13 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hfin : 5 * u ^ 13 ≤ (u ^ 6 / 4) ^ 2 := by
      have e1 : (u ^ 6 / 4) ^ 2 = u ^ 12 / 16 := by ring
      have e2 : 5 * u ^ 13 = (5 * u) * u ^ 12 := by ring
      rw [e1, e2]
      have h_step_52850 : 0 ≤ u ^ 12 := by positivity
      nlinarith
    linarith
  have hsq : √(H (fun o => aux_sym_1183 (fun y => F₀ y o) - auxDef_2782 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o))) ≤
      u ^ 6 / 4 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ u ^ 6 / 4)]
    exact Real.sqrt_le_sqrt h_step_53716
  have aux_sym_6595 : S ^ (-5 : ℝ) = u ^ 5 := by
    rw [Real.rpow_neg hS0.le, hu, inv_pow]; norm_cast
  rw [aux_sym_6595]
  calc 4 * (ϱ : ℝ) * √(H fun o => aux_sym_1183 (fun y => F₀ y o) - auxDef_2782 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o))
      ≤ 4 * S * (u ^ 6 / 4) := mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by linarith)
    _ = (S * u) * u ^ 5 := by ring
    _ = u ^ 5 := by rw [h_step_13458, one_mul]

end aux_sym_10207.AuxNs214.AuxNs5805.aux_sym_2427
