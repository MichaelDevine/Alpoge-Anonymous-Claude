module
public import Proofs.MvPolynomial.MvpolyIdealRingHom32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial TrivSqZeroExt

namespace AuxNs2311
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : AuxNs3260 ρ)
  {L : Type} [Field L] [Algebra k L]

theorem aeval_eq_of_mvpoly_lem_114 {R : Type} [CommRing R] [Algebra k R] {φ : MvPolynomial (Fin (r + 1)) k}
    {n : ℕ} (h : φ.IsHomogeneous n) (c : R) (x : Fin (r + 1) → R) : aeval (c • x) φ = c ^ n * aeval x φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 := h (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at aux_sym_8921
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem aeval_of_mvpoly_lem_38 {R : Type} [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun l => (inl (x l) + inr (y l) : DualNumber R)) p =
      inl (aeval x p) + inr (∑ l, y l * aeval x (pderiv l p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => ext <;> simp [algebraMap_eq_inl']
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext <;> simp [mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X]
    ext
    · simp
    · simp only [snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, op_smul_eq_mul,
        Derivation.leibniz, pderiv_X, map_add, map_mul, aeval_X, Pi.single_apply, mul_add, Finset.sum_add_distrib]
      simp [Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, add_comm]

theorem aux_lem_27231 {P : T.aux_sym_3628 L} {x : Fin (r + 1) → L} (h : T.AuxNs346 P x) {u : L} (hu : u ≠ 0) : T.AuxNs346 P (u • x) := by
  obtain ⟨j, hj, hP⟩ := h
  refine ⟨j, by simp [hj, hu], ?_⟩
  convert hP using 1
  ext l
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem aux_lem_4720 {P : T.aux_sym_3628 L} {j : Fin (r + 1)} {v : Fin (r + 1) → L} (h : T.aux_sym_6738 P j v) : T.AuxNs346 P v := by
  simpa using AuxNs5725.aux_lem_9099 T h one_ne_zero

theorem aux_ne_zero_lem_436 {P : T.aux_sym_3628 L} {x y : Fin (r + 1) → L} (hx : T.AuxNs346 P x) (hy : T.AuxNs346 P y) :
    ∃ u : L, u ≠ 0 ∧ y = u • x := by
  obtain ⟨j, hj, h_step_48230⟩ := hx
  obtain ⟨i, hi, hPi⟩ := hy
  have h := T.fld_2793 h_step_48230 hPi
  have hxi : x i ≠ 0 := by
    intro h0
    have := congrFun h j
    simp [h0, hj] at this
  refine ⟨y i / x i, div_ne_zero hi hxi, ?_⟩
  ext l
  have hl := congrFun h l
  simp only [Pi.smul_apply, smul_eq_mul] at hl ⊢
  rw [show x l = x j * ((x j)⁻¹ * x l) by field_simp, hl]
  field_simp

theorem aux_eq_lem_13837 {P Q : T.aux_sym_3628 L} {x : Fin (r + 1) → L} (hP : T.AuxNs346 P x) (hQ : T.AuxNs346 Q x) : P = Q := by
  obtain ⟨j, hj, h_step_48230⟩ := hP
  exact T.ext h_step_48230 (AuxNs5725.aux_lem_9597 T hQ (T.aux_sym_4741 h_step_48230) hj)

variable {ω : AuxNs3590 ρ}

theorem aux_lem_593 (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.aux_sym_3628 L) :
    ∃ (P' : ω.AuxStruct13 L) (x : Fin (r + 1) → L), P'.AuxNs346 x ∧ T.AuxNs346 P x := by
  obtain ⟨j, x, hx⟩ := T.cover P
  have h1 := T.aux_sym_4737 hx
  obtain ⟨P', hP'⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ h1.2 ⟨j, hΛ j, by simp [h1.1]⟩
  exact ⟨P', x, hP', aux_lem_4720 T hx⟩

def toAuxStruct13 (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.aux_sym_3628 L) : ω.AuxStruct13 L :=
  (aux_lem_593 T hρ hΛ P).choose

theorem aux_iff_lem_151 (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.aux_sym_3628 L) (x : Fin (r + 1) → L) :
    (toAuxStruct13 T hρ hΛ P).AuxNs346 x ↔ T.AuxNs346 P x := by
  obtain ⟨x₀, h1, h2⟩ := (aux_lem_593 T hρ hΛ P).choose_spec
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 h1 h
    exact aux_lem_27231 T h2 hu
  · obtain ⟨u, hu, rfl⟩ := aux_ne_zero_lem_436 T h2 h
    exact h1.smul hu

theorem aux_bijective_lem_23 (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.AuxStruct170 j) :
    Function.Bijective (toAuxStruct13 (L := L) T hρ hΛ) := by
  refine ⟨fun P Q hPQ => ?_, fun P' => ?_⟩
  · obtain ⟨x, h1, h2⟩ := (aux_lem_593 T hρ hΛ P).choose_spec
    have h3 : (toAuxStruct13 T hρ hΛ Q).AuxNs346 x := hPQ ▸ h1
    exact aux_eq_lem_13837 T h2 ((aux_iff_lem_151 T hρ hΛ Q x).mp h3)
  · have hrep := AuxNs3590.AuxStruct13.aux_lem_21389 P'
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hrep.aux_sym_356
    have hj' : P'.1.rep j ≠ 0 := hj
    have aux_sym_6589 := hrep.smul (inv_ne_zero hj')
    obtain ⟨P, hP⟩ := T.aux_sym_4273 (hT j) (by simp [hj']) (aux_sym_6589.aeval_lem_2 hρ)
    refine ⟨P, AuxNs3590.AuxStruct13.AuxNs346.ext ((aux_iff_lem_151 T hρ hΛ P _).mpr (aux_lem_4720 T hP)) aux_sym_6589⟩

def auxDef_8654 (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.AuxStruct170 j) : T.aux_sym_3628 L ≃ ω.AuxStruct13 L :=
  Equiv.ofBijective _ (aux_bijective_lem_23 T hρ hΛ hT)

theorem aux_iff_lem_1645 (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.AuxStruct170 j) (P : T.aux_sym_3628 L)
    (x : Fin (r + 1) → L) : (auxDef_8654 T hρ hΛ hT P).AuxNs346 x ↔ T.AuxNs346 P x :=
  aux_iff_lem_151 T hρ hΛ P x

end AuxNs2311
end AuxNs3019.AuxNs3294
