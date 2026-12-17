import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation2
import Proofs.Weierstrass.WeierstrassNumberFieldValuation
import Proofs.Derivation.DerivationKaehlerLinearMapEq
import Proofs.Derivation.DerivationEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.L.AuxNs2713

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem eq_of_ring_hom_lem_71 {E B : Type} [Field E] [CommRing B] (α : B →+* E) (u : B) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem eq_of_weierstrass_lem_98 {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    {h : W.Nonsingular a b} {h' : W.Nonsingular c d} (e1 : a = c) (e2 : b = d) :
    Point.some a b h = Point.some c d h' := by
  subst e1; subst e2; rfl

theorem eq_of_weierstrass_lem_61 {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    (h' : W.Nonsingular c d) (e1 : a = c) (e2 : b = d) :
    ∃ hi : W.Nonsingular a b, Point.some a b hi = Point.some c d h' := by
  subst e1; subst e2; exact ⟨h', rfl⟩

theorem aux_eq_lem_3841 {L : Type} [Field L] (O : ValuationSubring L) (a b : L)
    (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) (h : O.valuation (a * b) = 1) :
    O.valuation a = 1 ∧ O.valuation b = 1 := by
  rw [map_mul] at h
  have h1 : O.valuation a * O.valuation b ≤ O.valuation a * 1 := mul_le_mul' (le_refl _) hb
  have h2 : O.valuation a * O.valuation b ≤ 1 * O.valuation b := mul_le_mul' ha (le_refl _)
  rw [h, mul_one] at h1
  rw [h, one_mul] at h2
  exact ⟨le_antisymm ha h1, le_antisymm hb h2⟩

section h_step_30373

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 aux_sym_2778 : L) (hx : x1 ∈ O) (hy : aux_sym_2778 ∈ O)

def aux_sym_5290 : aux_sym_7019 O x1 aux_sym_2778 hx hy →+* L := (algebraMap O L).comp (aux_sym_9029 O x1 aux_sym_2778 hx hy)

theorem alg_hom_eq_of_mvpoly_lem_5 (p : MvPolynomial (Fin 2) O) :
    aux_sym_9029 O x1 aux_sym_2778 hx hy (algebraMap _ (aux_sym_7019 O x1 aux_sym_2778 hx hy) p) = aux_sym_8985 O x1 aux_sym_2778 hx hy p := by
  unfold aux_sym_9029; exact IsLocalization.lift_eq _ _

theorem aux_eq_lem_5047 : aux_sym_5290 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) = x1 := by
  simp [aux_sym_5290, mvpolyAlgHomDef, alg_hom_eq_of_mvpoly_lem_5, aux_sym_8985]

theorem aux_eq_lem_12123 : aux_sym_5290 O x1 aux_sym_2778 hx hy (aux_sym_10926 O x1 aux_sym_2778 hx hy) = aux_sym_2778 := by
  simp [aux_sym_5290, aux_sym_10926, alg_hom_eq_of_mvpoly_lem_5, aux_sym_8985]

theorem aux_lem_7546 (a : aux_sym_7019 O x1 aux_sym_2778 hx hy) (h : IsUnit (aux_sym_9029 O x1 aux_sym_2778 hx hy a)) : IsUnit a := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (aux_sym_5665 O x1 aux_sym_2778 hx hy).primeCompl a
  have hspec := IsLocalization.mk'_spec (aux_sym_7019 O x1 aux_sym_2778 hx hy) p s
  have hs : IsUnit (aux_sym_8985 O x1 aux_sym_2778 hx hy s) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => s.2 (RingHom.mem_ker.2 h0)
  have hp : IsUnit (aux_sym_8985 O x1 aux_sym_2778 hx hy p) := by
    have := congrArg (aux_sym_9029 O x1 aux_sym_2778 hx hy) hspec
    rw [map_mul, alg_hom_eq_of_mvpoly_lem_5, alg_hom_eq_of_mvpoly_lem_5] at this
    rw [← this]; exact h.mul hs
  have hpc : p ∈ (aux_sym_5665 O x1 aux_sym_2778 hx hy).primeCompl := fun hm => by
    have h0 := RingHom.mem_ker.1 (show p ∈ RingHom.ker _ from hm)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hp h0
  exact (IsLocalization.AtPrime.isUnit_mk'_iff (aux_sym_7019 O x1 aux_sym_2778 hx hy) (aux_sym_5665 O x1 aux_sym_2778 hx hy) p s).2 hpc

theorem aux_lem_5234 (a : aux_sym_7019 O x1 aux_sym_2778 hx hy) (h : O.valuation (aux_sym_5290 O x1 aux_sym_2778 hx hy a) = 1) : IsUnit a :=
  aux_lem_7546 O x1 aux_sym_2778 hx hy a ((ValuationSubring.valuation_eq_one_iff O _).2 h)

theorem aux_sym_4868 (hw : IsUnit (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - 1))) :
    aux_sym_10926 O x1 aux_sym_2778 hx hy ^ 2 = mvpolyAlgHomDef O x1 aux_sym_2778 hx hy ^ 3 - (1 + aux_sym_966 O x1 aux_sym_2778 hx hy) * mvpolyAlgHomDef O x1 aux_sym_2778 hx hy ^ 2 +
      aux_sym_966 O x1 aux_sym_2778 hx hy * mvpolyAlgHomDef O x1 aux_sym_2778 hx hy := by
  have h := Ring.mul_inverse_cancel _ hw
  unfold aux_sym_966
  linear_combination (-(aux_sym_10926 O x1 aux_sym_2778 hx hy ^ 2)) * h

theorem aux_eq_lem_13668 (u : aux_sym_7019 O x1 aux_sym_2778 hx hy) :
    evalDef_4 O x1 aux_sym_2778 hx hy u = 3 * u ^ 2 - 2 * (1 + aux_sym_966 O x1 aux_sym_2778 hx hy) * u + aux_sym_966 O x1 aux_sym_2778 hx hy := by
  simp [evalDef_4, aux_sym_10732]; ring

theorem of_ring_hom_lem_124 {E : Type} [Field E] (α : aux_sym_7019 O x1 aux_sym_2778 hx hy →+* E) (l' : E)
    (hl : α (aux_sym_966 O x1 aux_sym_2778 hx hy) = l') (h_step_49017 : IsUnit (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy))
    (hw : IsUnit (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - 1))) :
    (aux_sym_7379 l').toAffine.Nonsingular (α (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) (α (aux_sym_10926 O x1 aux_sym_2778 hx hy)) := by
  rw [nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [equation_iff]
    have := congrArg α (aux_sym_4868 O x1 aux_sym_2778 hx hy hw)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, hl] at this
    simp only [aux_sym_7379, aux_decl_67]
    linear_combination this
  · have := (h_step_49017.map α).ne_zero
    rw [map_mul, map_ofNat] at this
    simpa [aux_sym_7379] using this

theorem le_of_ring_hom_lem_2 {E : Type} [Field E] [DecidableEq E] (α : aux_sym_7019 O x1 aux_sym_2778 hx hy →+* E) (l' : E)
    (hl : α (aux_sym_966 O x1 aux_sym_2778 hx hy) = l') (h_step_49017 : IsUnit (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy))
    (h1 : (aux_sym_7379 l').toAffine.Nonsingular (α (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) (α (aux_sym_10926 O x1 aux_sym_2778 hx hy))) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((auxDef_4087 O x1 aux_sym_2778 hx hy j).1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) →
      ∃ hi : (aux_sym_7379 l').toAffine.Nonsingular (α (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1)
          (α (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).2),
        Point.some _ _ hi = (n + 2) • Point.some _ _ h1 := by
  have hay : α (aux_sym_10926 O x1 aux_sym_2778 hx hy) ≠ (aux_sym_7379 l').toAffine.negY (α (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) (α (aux_sym_10926 O x1 aux_sym_2778 hx hy)) := by
    have h0 := (h_step_49017.map α).ne_zero
    rw [map_mul, map_ofNat] at h0
    simp only [negY, aux_sym_7379]
    intro h; apply h0; linear_combination h
  intro n
  induction n with
  | zero =>
    intro _
    show ∃ hi : (aux_sym_7379 l').toAffine.Nonsingular (α (auxDef_4087 O x1 aux_sym_2778 hx hy 2).1) (α (auxDef_4087 O x1 aux_sym_2778 hx hy 2).2),
        Point.some _ _ hi = 2 • Point.some _ _ h1
    rw [two_nsmul, Point.add_self_of_Y_ne hay]
    have aux_sym_8119 := slope_of_Y_ne (W := (aux_sym_7379 l').toAffine) rfl hay
    apply eq_of_weierstrass_lem_61
    · show α ((weierstrassDef_65 (aux_sym_966 O x1 aux_sym_2778 hx hy)).toAffine.addX (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)
        (evalDef_4 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) * Ring.inverse (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy))) = _
      rw [aux_sym_8119, aux_eq_lem_13668]
      simp only [addX, negY, weierstrassDef_65, aux_sym_7379, aux_decl_67, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_ofNat, map_zero, eq_of_ring_hom_lem_71 α _ h_step_49017, hl]
      ring
    · show α ((weierstrassDef_65 (aux_sym_966 O x1 aux_sym_2778 hx hy)).toAffine.addY (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)
        (aux_sym_10926 O x1 aux_sym_2778 hx hy)
        (evalDef_4 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) * Ring.inverse (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy))) = _
      rw [aux_sym_8119, aux_eq_lem_13668]
      simp only [addY, negAddY, addX, negY, weierstrassDef_65, aux_sym_7379, aux_decl_67, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_ofNat, map_zero, eq_of_ring_hom_lem_71 α _ h_step_49017, hl]
      ring
  | succ n ih =>
    intro hu
    obtain ⟨hi, hP⟩ := ih (fun j hj hjn => hu j hj (by omega))
    show ∃ hi : (aux_sym_7379 l').toAffine.Nonsingular (α (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 3)).1)
        (α (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 3)).2), Point.some _ _ hi = (n + 2 + 1) • Point.some _ _ h1
    have hu2 := hu (n + 2) (by omega) (by omega)
    have aux_sym_8036 : α (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 ≠ α (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) := by
      have h0 := (hu2.map α).ne_zero
      rw [map_sub] at h0
      exact sub_ne_zero.1 h0
    rw [succ_nsmul, ← hP, Point.add_of_X_ne aux_sym_8036]
    have aux_sym_8119 := slope_of_X_ne (W := (aux_sym_7379 l').toAffine) (y₁ := α (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).2)
      (y₂ := α (aux_sym_10926 O x1 aux_sym_2778 hx hy)) aux_sym_8036
    apply eq_of_weierstrass_lem_61
    · show α ((weierstrassDef_65 (aux_sym_966 O x1 aux_sym_2778 hx hy)).toAffine.addX (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)
        (((auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).2 - aux_sym_10926 O x1 aux_sym_2778 hx hy) *
          Ring.inverse ((auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy))) = _
      rw [aux_sym_8119]
      simp only [addX, weierstrassDef_65, aux_sym_7379, aux_decl_67, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_zero, eq_of_ring_hom_lem_71 α _ hu2, hl]
      ring
    · show α ((weierstrassDef_65 (aux_sym_966 O x1 aux_sym_2778 hx hy)).toAffine.addY (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)
        (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).2
        (((auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).2 - aux_sym_10926 O x1 aux_sym_2778 hx hy) *
          Ring.inverse ((auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy))) = _
      rw [aux_sym_8119]
      simp only [addY, negAddY, addX, negY, weierstrassDef_65, aux_sym_7379, aux_decl_67, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_zero, eq_of_ring_hom_lem_71 α _ hu2, hl]
      ring

end h_step_30373

end

end aux_sym_8266.L.AuxNs2713

namespace aux_sym_8266.L.AuxNs2713

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Main

variable {L : Type} [Field L]

theorem aux_le_lem_7896 (O : ValuationSubring L) (n : ℕ) : O.valuation (n : L) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff O _).2 (natCast_mem O n)

theorem aux_eq_lem_149 (O : ValuationSubring L) (N : ℕ) (h_step_41334 : O.valuation (2 * (N : L)) = 1) :
    O.valuation (2 : L) = 1 ∧ O.valuation (N : L) = 1 :=
  aux_eq_lem_3841 O 2 N (by exact_mod_cast aux_le_lem_7896 O 2) (aux_le_lem_7896 O N) h_step_41334

theorem aux_eq_lem_2380 {l a : L} (h : (aux_sym_7379 l).toAffine.Nonsingular a 0) :
    -Point.some a 0 h = Point.some a 0 h := by
  rw [Point.neg_some]; exact eq_of_weierstrass_lem_98 rfl (by simp [negY, aux_sym_7379])

variable [DecidableEq L]

theorem aux_eq_zero_lem_1835 {l a : L} (h : (aux_sym_7379 l).toAffine.Nonsingular a 0) (n : ℕ) :
    (2 * n) • Point.some a 0 h = 0 := by
  have h2 : Point.some a 0 h + Point.some a 0 h = 0 := by
    nth_rw 2 [← aux_eq_lem_2380 h]; exact add_neg_cancel _
  rw [mul_nsmul, two_nsmul, h2, smul_zero]

variable [CharZero L]

theorem aux_mem_lem_1422 (hint : aux_sym_8266.C.auxDef_10903) (aux_sym_7933 x1 aux_sym_2778 : L) (h : (aux_sym_7379 aux_sym_7933).toAffine.Nonsingular x1 aux_sym_2778) (N : ℕ)
    (O : ValuationSubring L) (hN : 5 ≤ N) (h_step_26621 : addOrderOf (Point.some x1 aux_sym_2778 h) = N)
    (hU : auxDef_10305 O aux_sym_7933 N) : x1 ∈ O ∧ aux_sym_2778 ∈ O := by
  obtain ⟨h_step_41334, -, h_step_756, h_step_7583⟩ := hU
  have h_step_208 : N • Point.some x1 aux_sym_2778 h = 0 := h_step_26621 ▸ addOrderOf_nsmul_eq_zero _
  have hP0 : Point.some x1 aux_sym_2778 h ≠ 0 := by simp
  obtain ⟨h1, h2⟩ := hint L O aux_sym_7933 N (by omega) h_step_41334 h_step_756 h_step_7583 _ h_step_208 hP0
  exact ⟨(O.valuation_le_one_iff x1).1 h1, (O.valuation_le_one_iff aux_sym_2778).1 h2⟩

theorem aux_le_lem_1279 (h_step_241 : aux_sym_8266.C.auxDef_14119) (hdiff : aux_sym_8266.C.auxDef_10434) (aux_sym_7933 x1 aux_sym_2778 : L)
    (h : (aux_sym_7379 aux_sym_7933).toAffine.Nonsingular x1 aux_sym_2778) (N : ℕ) (O : ValuationSubring L) (hN : 5 ≤ N)
    (h_step_26621 : addOrderOf (Point.some x1 aux_sym_2778 h) = N) (hU : auxDef_10305 O aux_sym_7933 N) (hx : x1 ∈ O) (hy : aux_sym_2778 ∈ O) :
    O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧ O.valuation aux_sym_2778 = 1 ∧
      IsUnit (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy) ∧ IsUnit (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - 1)) ∧
      aux_sym_5290 O x1 aux_sym_2778 hx hy (aux_sym_966 O x1 aux_sym_2778 hx hy) = aux_sym_7933 ∧
      ∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((auxDef_4087 O x1 aux_sym_2778 hx hy i).1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) := by
  obtain ⟨P, h_step_45036⟩ : ∃ P, P = Point.some x1 aux_sym_2778 h := ⟨_, rfl⟩
  rw [← h_step_45036] at h_step_26621
  obtain ⟨h_step_41334, -, h_step_756, h_step_7583⟩ := hU
  have h_step_17229 : aux_sym_7933 ≠ 0 := by rintro rfl; simp at h_step_756
  have aux_sym_2961 : aux_sym_7933 ≠ 1 := by rintro rfl; simp at h_step_7583
  have h_step_7190 : 0 < N := by omega
  have h_step_208 : N • P = 0 := h_step_26621 ▸ addOrderOf_nsmul_eq_zero _
  have aux_sym_4595 : ∀ i, 0 < i → i < N → i • P ≠ 0 := fun i h0 hi =>
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (h_step_26621 ▸ hi)
  have hP0 : P ≠ 0 := by simpa using aux_sym_4595 1 one_pos (by omega)
  obtain ⟨aux_sym_3543, -⟩ := aux_eq_lem_149 O N h_step_41334
  have hyv : O.valuation aux_sym_2778 = 1 := by
    have := h_step_241 L O aux_sym_7933 N h_step_7190 h_step_41334 h_step_756 h_step_7583 P h_step_208 hP0 (aux_sym_4595 2 (by norm_num) (by omega))
    rw [h_step_45036] at this; exact this
  have h_step_12438 : O.valuation (2 * (((2 * N : ℕ)) : L)) = 1 := by
    push_cast; rw [map_mul, aux_sym_3543, h_step_41334, one_mul]
  have h_step_41752 : ∀ (a : L) (ha : (aux_sym_7379 aux_sym_7933).toAffine.Nonsingular a 0), O.valuation (x1 - a) = 1 := by
    intro a ha
    have hQ := aux_eq_zero_lem_1835 ha N
    have h_step_8187 : 2 • Point.some a 0 ha = 0 := by simpa using aux_eq_zero_lem_1835 ha 1
    have aux_sym_8036 : P ≠ Point.some a 0 ha := fun he => aux_sym_4595 2 (by norm_num) (by omega) (by rw [he]; exact h_step_8187)
    have hne' : P ≠ -Point.some a 0 ha := by rw [aux_eq_lem_2380]; exact aux_sym_8036
    have h_step_17208 : Point.some a 0 ha ≠ 0 := by intro h0; cases h0
    have h_step_33261 : (2 * N) • P = 0 := by rw [mul_nsmul', h_step_208, smul_zero]
    have := hdiff L O aux_sym_7933 (2 * N) (by omega) h_step_12438 h_step_756 h_step_7583 _ _ h_step_33261 hQ hP0 h_step_17208 aux_sym_8036 hne'
    rw [h_step_45036] at this; exact this
  have hvx : O.valuation x1 = 1 := by simpa using h_step_41752 0 (aux_lem_21977 h_step_17229)
  have he1 : (aux_sym_7379 aux_sym_7933).toAffine.Nonsingular 1 0 := by
    rw [nonsingular_iff']
    refine ⟨by rw [equation_iff]; simp only [aux_sym_7379, aux_decl_67]; ring, Or.inl ?_⟩
    simp only [aux_sym_7379, aux_decl_67]
    intro hc; apply aux_sym_2961; linear_combination hc
  have h_step_48388 : O.valuation (x1 - 1) = 1 := h_step_41752 1 he1
  have h_step_49017 : IsUnit (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy) := aux_lem_5234 O x1 aux_sym_2778 hx hy _
    (by rw [map_mul, map_ofNat, aux_eq_lem_12123, map_mul, aux_sym_3543, hyv, one_mul])
  have hw : IsUnit (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - 1)) := aux_lem_5234 O x1 aux_sym_2778 hx hy _
    (by rw [map_mul, map_sub, map_one, aux_eq_lem_5047, map_mul, hvx, h_step_48388, one_mul])
  have hl : aux_sym_5290 O x1 aux_sym_2778 hx hy (aux_sym_966 O x1 aux_sym_2778 hx hy) = aux_sym_7933 := by
    have hx0 : x1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hvx; exact zero_ne_one hvx
    have h_step_40006 : x1 - 1 ≠ 0 := fun h0 => by rw [h0, map_zero] at h_step_48388; exact zero_ne_one h_step_48388
    have he : aux_sym_2778 ^ 2 = x1 ^ 3 - (1 + aux_sym_7933) * x1 ^ 2 + aux_sym_7933 * x1 := by
      have := (equation_iff x1 aux_sym_2778).1 h.1
      simp only [aux_sym_7379, aux_decl_67] at this; linear_combination this
    unfold aux_sym_966
    rw [map_sub, map_mul, map_pow, eq_of_ring_hom_lem_71 _ _ hw, map_mul, map_sub, map_one, aux_eq_lem_5047, aux_eq_lem_12123, he]
    field_simp
    ring
  have h_step_48525 := of_ring_hom_lem_124 O x1 aux_sym_2778 hx hy (aux_sym_5290 O x1 aux_sym_2778 hx hy) aux_sym_7933 hl h_step_49017 hw
  have h_step_40482 : Point.some _ _ h_step_48525 = P := by rw [h_step_45036]; exact eq_of_weierstrass_lem_98 (aux_eq_lem_5047 ..) (aux_eq_lem_12123 ..)
  refine ⟨hvx, h_step_48388, hyv, h_step_49017, hw, hl, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro aux_sym_3241 aux_sym_11024
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    obtain ⟨hi, hPi⟩ := le_of_ring_hom_lem_2 O x1 aux_sym_2778 hx hy (aux_sym_5290 O x1 aux_sym_2778 hx hy) aux_sym_7933 hl h_step_49017 h_step_48525 j
      (fun j' hj' h_step_12506 => IH j' (by omega) hj' (by omega))
    rw [h_step_40482] at hPi
    have hS : aux_sym_10735 ((j + 2) • P) = aux_sym_5290 O x1 aux_sym_2778 hx hy (auxDef_4087 O x1 aux_sym_2778 hx hy (j + 2)).1 := by
      rw [← hPi]; rfl
    have h_step_44574 : N • ((j + 2) • P) = 0 := by rw [smul_comm, h_step_208, smul_zero]
    have hS0 := aux_sym_4595 (j + 2) (by omega) (by omega)
    have hST : (j + 2) • P ≠ P := fun he => aux_sym_4595 (j + 1) (by omega) (by omega)
      (by rw [show j + 2 = (j + 1) + 1 from rfl, succ_nsmul] at he; exact add_eq_right.mp he)
    have h_step_2687 : (j + 2) • P ≠ -P := fun he => aux_sym_4595 (j + 3) (by omega) (by omega)
      (by rw [show j + 3 = (j + 2) + 1 from rfl, succ_nsmul, he, neg_add_cancel])
    have aux_sym_6589 := hdiff L O aux_sym_7933 N h_step_7190 h_step_41334 h_step_756 h_step_7583 _ _ h_step_44574 h_step_208 hS0 hP0 hST h_step_2687
    rw [hS, h_step_45036] at aux_sym_6589
    apply aux_lem_5234
    rw [map_sub, aux_eq_lem_5047]; exact aux_sym_6589

end Main

end

end aux_sym_8266.L.AuxNs2713

namespace aux_sym_8266.L

open WeierstrassCurve.Affine

theorem aux_lem_27519 (hint : aux_sym_8266.C.auxDef_10903) (h_step_241 : aux_sym_8266.C.auxDef_14119) (hdiff : aux_sym_8266.C.auxDef_10434) : aux_sym_8266.L.ringHomDef_109 := by
  intro L _ _ _ aux_sym_7933 x1 aux_sym_2778 h N O hN h_step_26621 hU
  obtain ⟨hx, hy⟩ := AuxNs2713.aux_mem_lem_1422 hint aux_sym_7933 x1 aux_sym_2778 h N O hN h_step_26621 hU
  obtain ⟨hvx, h_step_48388, -, h_step_49017, hw, hl, hu⟩ := AuxNs2713.aux_le_lem_1279 h_step_241 hdiff aux_sym_7933 x1 aux_sym_2778 h N O hN h_step_26621 hU hx hy
  refine ⟨hx, hy, hvx, h_step_48388, h_step_49017, hu, hw, hl, ?_⟩
  intro E _ _ α i aux_sym_8999 aux_sym_11024
  have h1 := AuxNs2713.of_ring_hom_lem_124 O x1 aux_sym_2778 hx hy α _ rfl h_step_49017 hw
  refine ⟨h1, ?_⟩
  rcases i with _ | _ | j
  · omega
  · exact ⟨h1, (one_nsmul _).symm⟩
  · exact AuxNs2713.le_of_ring_hom_lem_2 O x1 aux_sym_2778 hx hy α _ rfl h_step_49017 h1 j (fun j' hj' h_step_12506 => hu j' hj' (by omega))

end aux_sym_8266.L

namespace aux_sym_8266.L.AuxNs2713

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Deriv

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 aux_sym_2778 : L) (hx : x1 ∈ O) (hy : aux_sym_2778 ∈ O)

theorem derivation_eq_lem_39 (hw : IsUnit (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - 1))) :
    ∃ d : Derivation ℤ (aux_sym_7019 O x1 aux_sym_2778 hx hy) (aux_sym_7019 O x1 aux_sym_2778 hx hy), derivationAlgHomDef_27 (O := O) d ∧
      d (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) = 2 * aux_sym_10926 O x1 aux_sym_2778 hx hy ∧
      d (aux_sym_10926 O x1 aux_sym_2778 hx hy) = evalDef_4 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) := by
  let W : MvPolynomial (Fin 2) O := MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)
  let aux_sym_1531 : Derivation O (MvPolynomial (Fin 2) O) (MvPolynomial (Fin 2) O) :=
    MvPolynomial.mkDerivation O ![2 * MvPolynomial.X 1 * W,
      W * (3 * MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 0) +
        (1 - 2 * MvPolynomial.X 0) * (MvPolynomial.X 0 * W - MvPolynomial.X 1 ^ 2)]
  obtain ⟨D', hD', -⟩ := aux_sym_8266.G.aux_lem_28559 ℤ (MvPolynomial (Fin 2) O) (aux_sym_7019 O x1 aux_sym_2778 hx hy)
    (aux_sym_5665 O x1 aux_sym_2778 hx hy).primeCompl (aux_sym_1531.restrictScalars ℤ)
  have hR : ∀ p, (aux_sym_1531.restrictScalars ℤ) p = aux_sym_1531 p := fun _ => rfl
  have h_step_54353 : algebraMap (MvPolynomial (Fin 2) O) (aux_sym_7019 O x1 aux_sym_2778 hx hy) (MvPolynomial.X 0) = mvpolyAlgHomDef O x1 aux_sym_2778 hx hy := rfl
  have hX1 : algebraMap (MvPolynomial (Fin 2) O) (aux_sym_7019 O x1 aux_sym_2778 hx hy) (MvPolynomial.X 1) = aux_sym_10926 O x1 aux_sym_2778 hx hy := rfl
  have h := Ring.mul_inverse_cancel _ hw
  refine ⟨Ring.inverse (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - 1)) • D', ?_, ?_, ?_⟩
  · intro c
    have : IsScalarTower O (MvPolynomial (Fin 2) O) (aux_sym_7019 O x1 aux_sym_2778 hx hy) :=
      inferInstanceAs (IsScalarTower O _ (Localization.AtPrime (aux_sym_5665 O x1 aux_sym_2778 hx hy)))
    rw [Derivation.smul_apply, IsScalarTower.algebraMap_apply O (MvPolynomial (Fin 2) O) (aux_sym_7019 O x1 aux_sym_2778 hx hy), hD',
      hR, Derivation.map_algebraMap, map_zero, smul_zero]
  · rw [Derivation.smul_apply, ← h_step_54353, hD', hR]
    simp only [aux_sym_1531, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_zero, map_mul, map_sub, map_ofNat,
      map_one, h_step_54353, hX1, smul_eq_mul]
    linear_combination (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy) * h
  · rw [Derivation.smul_apply, ← hX1, hD', hR]
    simp only [aux_sym_1531, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_mul, map_sub, map_ofNat, map_one, map_pow, map_add, h_step_54353, hX1, smul_eq_mul]
    rw [aux_eq_lem_13668]
    unfold aux_sym_966
    linear_combination (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy ^ 2 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) * h

theorem eq_zero_of_derivation_lem_89 (d : Derivation ℤ (aux_sym_7019 O x1 aux_sym_2778 hx hy) (aux_sym_7019 O x1 aux_sym_2778 hx hy)) (hw : IsUnit (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - 1)))
    (hdx : d (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) = 2 * aux_sym_10926 O x1 aux_sym_2778 hx hy)
    (hdy : d (aux_sym_10926 O x1 aux_sym_2778 hx hy) = evalDef_4 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) :
    d (aux_sym_966 O x1 aux_sym_2778 hx hy) = 0 := by
  have h := Ring.mul_inverse_cancel _ hw
  have h_step_54001 : d (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - 1)) =
      (2 * mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - 1) * (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy) := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hdx]; simp only [smul_eq_mul]; ring
  have hdu := eq_of_derivation_lem_380 d _ _ h
  rw [h_step_54001] at hdu
  rw [aux_eq_lem_13668] at hdy
  unfold aux_sym_966 at hdy ⊢
  rw [map_sub, Derivation.leibniz, hdu, pow_two, Derivation.leibniz, hdx, hdy]
  simp only [smul_eq_mul]
  linear_combination (-2 * aux_sym_10926 O x1 aux_sym_2778 hx hy) * h

theorem le_of_derivation_lem_113 (d : Derivation ℤ (aux_sym_7019 O x1 aux_sym_2778 hx hy) (aux_sym_7019 O x1 aux_sym_2778 hx hy)) (h_step_49017 : IsUnit (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy))
    (hw : IsUnit (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - 1)))
    (hdx : d (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) = 2 * aux_sym_10926 O x1 aux_sym_2778 hx hy)
    (hdy : d (aux_sym_10926 O x1 aux_sym_2778 hx hy) = 3 * mvpolyAlgHomDef O x1 aux_sym_2778 hx hy ^ 2 - 2 * (1 + aux_sym_966 O x1 aux_sym_2778 hx hy) * mvpolyAlgHomDef O x1 aux_sym_2778 hx hy +
      aux_sym_966 O x1 aux_sym_2778 hx hy)
    (hdl : d (aux_sym_966 O x1 aux_sym_2778 hx hy) = 0) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((auxDef_4087 O x1 aux_sym_2778 hx hy j).1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) →
      d (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 = 2 * ((n + 2 : ℕ) : aux_sym_7019 O x1 aux_sym_2778 hx hy) * (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).2 ∧
      d (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).2 = ((n + 2 : ℕ) : aux_sym_7019 O x1 aux_sym_2778 hx hy) *
        (3 * (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 ^ 2 - 2 * (1 + aux_sym_966 O x1 aux_sym_2778 hx hy) * (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 +
          aux_sym_966 O x1 aux_sym_2778 hx hy) ∧
      (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).2 ^ 2 = (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 ^ 3 -
        (1 + aux_sym_966 O x1 aux_sym_2778 hx hy) * (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 ^ 2 +
          aux_sym_966 O x1 aux_sym_2778 hx hy * (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 := by
  intro n
  induction n with
  | zero =>
    intro _
    have hx2 : (auxDef_4087 O x1 aux_sym_2778 hx hy 2).1 =
        (evalDef_4 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) * Ring.inverse (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy)) ^ 2 +
          (1 + aux_sym_966 O x1 aux_sym_2778 hx hy) - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy := by
      show (weierstrassDef_65 (aux_sym_966 O x1 aux_sym_2778 hx hy)).toAffine.addX (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)
        (evalDef_4 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) * Ring.inverse (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy)) = _
      simp only [addX, weierstrassDef_65]; ring
    have hy2 : (auxDef_4087 O x1 aux_sym_2778 hx hy 2).2 =
        -((evalDef_4 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) * Ring.inverse (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy)) *
          ((auxDef_4087 O x1 aux_sym_2778 hx hy 2).1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) + aux_sym_10926 O x1 aux_sym_2778 hx hy) := by
      rw [show (auxDef_4087 O x1 aux_sym_2778 hx hy 2).2 = (weierstrassDef_65 (aux_sym_966 O x1 aux_sym_2778 hx hy)).toAffine.addY (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)
          (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) (aux_sym_10926 O x1 aux_sym_2778 hx hy)
          (evalDef_4 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) * Ring.inverse (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy)) from rfl,
        show (auxDef_4087 O x1 aux_sym_2778 hx hy 2).1 = (weierstrassDef_65 (aux_sym_966 O x1 aux_sym_2778 hx hy)).toAffine.addX (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)
          (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)
          (evalDef_4 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) * Ring.inverse (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, weierstrassDef_65]; ring
    have key := eq_of_derivation_lem_806 d (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) (aux_sym_10926 O x1 aux_sym_2778 hx hy) (aux_sym_966 O x1 aux_sym_2778 hx hy)
      (Ring.inverse (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy)) _ _ _ (aux_sym_4868 O x1 aux_sym_2778 hx hy hw)
      (Ring.mul_inverse_cancel _ h_step_49017) hdx hdy hdl (by rw [aux_eq_lem_13668]) hx2 hy2
    show d (auxDef_4087 O x1 aux_sym_2778 hx hy 2).1 = 2 * ((2 : ℕ) : aux_sym_7019 O x1 aux_sym_2778 hx hy) * (auxDef_4087 O x1 aux_sym_2778 hx hy 2).2 ∧ _
    push_cast
    exact key
  | succ n ih =>
    intro hu
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj hjn => hu j hj (by omega))
    have ht := Ring.mul_inverse_cancel _ (hu (n + 2) (by omega) (by omega))
    have hx3 : (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 3)).1 =
        (((auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).2 - aux_sym_10926 O x1 aux_sym_2778 hx hy) *
          Ring.inverse ((auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) ^ 2 +
          (1 + aux_sym_966 O x1 aux_sym_2778 hx hy) - (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy := by
      show (weierstrassDef_65 (aux_sym_966 O x1 aux_sym_2778 hx hy)).toAffine.addX (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)
        (((auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).2 - aux_sym_10926 O x1 aux_sym_2778 hx hy) *
          Ring.inverse ((auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) = _
      simp only [addX, weierstrassDef_65]; ring
    have h_step_40754 : (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 3)).2 =
        -((((auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).2 - aux_sym_10926 O x1 aux_sym_2778 hx hy) *
          Ring.inverse ((auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) *
          ((auxDef_4087 O x1 aux_sym_2778 hx hy (n + 3)).1 - (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1) + (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).2) := by
      rw [show (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 3)).2 = (weierstrassDef_65 (aux_sym_966 O x1 aux_sym_2778 hx hy)).toAffine.addY
          (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).2
          (((auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).2 - aux_sym_10926 O x1 aux_sym_2778 hx hy) *
            Ring.inverse ((auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) from rfl,
        show (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 3)).1 = (weierstrassDef_65 (aux_sym_966 O x1 aux_sym_2778 hx hy)).toAffine.addX
          (auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)
          (((auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).2 - aux_sym_10926 O x1 aux_sym_2778 hx hy) *
            Ring.inverse ((auxDef_4087 O x1 aux_sym_2778 hx hy (n + 2)).1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, weierstrassDef_65]; ring
    have key := aux_lem_8911 d (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) (aux_sym_10926 O x1 aux_sym_2778 hx hy) (aux_sym_966 O x1 aux_sym_2778 hx hy) _ _ _
      ((n + 2 : ℕ) : aux_sym_7019 O x1 aux_sym_2778 hx hy) _ _ _ (aux_sym_4868 O x1 aux_sym_2778 hx hy hw) h3 ht hdx hdy hdl h1 h2 rfl hx3 h_step_40754
    have hk : ((n + 1 + 2 : ℕ) : aux_sym_7019 O x1 aux_sym_2778 hx hy) = ((n + 2 : ℕ) : aux_sym_7019 O x1 aux_sym_2778 hx hy) + 1 := by push_cast; ring
    rw [hk]
    exact key

end Deriv

end

end aux_sym_8266.L.AuxNs2713

namespace aux_sym_8266.L

open WeierstrassCurve.Affine

theorem aux_lem_8588 (h_step_241 : aux_sym_8266.C.auxDef_14119) (hdiff : aux_sym_8266.C.auxDef_10434) : aux_sym_8266.L.derivationDef_120 := by
  intro L _ _ _ aux_sym_7933 x1 aux_sym_2778 h N O hN h_step_26621 hU hx hy
  obtain ⟨hvx, h_step_48388, hyv, h_step_49017, hw, hl, hu⟩ :=
    AuxNs2713.aux_le_lem_1279 h_step_241 hdiff aux_sym_7933 x1 aux_sym_2778 h N O hN h_step_26621 hU hx hy
  obtain ⟨d, h_step_43160, hdx, hdy⟩ := AuxNs2713.derivation_eq_lem_39 O x1 aux_sym_2778 hx hy hw
  have hdl := AuxNs2713.eq_zero_of_derivation_lem_89 O x1 aux_sym_2778 hx hy d hw hdx hdy
  have h_step_11672 := hdy
  rw [AuxNs2713.aux_eq_lem_13668] at h_step_11672
  have h_step_31441 := AuxNs2713.le_of_derivation_lem_113 O x1 aux_sym_2778 hx hy d h_step_49017 hw hdx h_step_11672 hdl
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have h_step_48525 := AuxNs2713.of_ring_hom_lem_124 O x1 aux_sym_2778 hx hy (AuxNs2713.aux_sym_5290 O x1 aux_sym_2778 hx hy) aux_sym_7933 hl h_step_49017 hw
  have h_step_40482 : Point.some _ _ h_step_48525 = Point.some x1 aux_sym_2778 h :=
    AuxNs2713.eq_of_weierstrass_lem_98 (AuxNs2713.aux_eq_lem_5047 ..) (AuxNs2713.aux_eq_lem_12123 ..)
  obtain ⟨hi, hPi⟩ := AuxNs2713.le_of_ring_hom_lem_2 O x1 aux_sym_2778 hx hy (AuxNs2713.aux_sym_5290 O x1 aux_sym_2778 hx hy) aux_sym_7933 hl h_step_49017 h_step_48525 m
    (fun j hj hjm => hu j hj (by omega))
  have h_step_208 : (m + 3) • Point.some x1 aux_sym_2778 h = 0 := h_step_26621 ▸ addOrderOf_nsmul_eq_zero _
  have hneg : (m + 2) • Point.some x1 aux_sym_2778 h = -Point.some x1 aux_sym_2778 h := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul]; exact h_step_208
  rw [h_step_40482, hneg, Point.neg_some] at hPi
  obtain ⟨hX, hY⟩ := Point.some.inj hPi
  simp only [negY, aux_sym_7379, zero_mul, sub_zero] at hY
  have hh : aux_sym_1977 O x1 aux_sym_2778 hx hy (m + 3) = (auxDef_4087 O x1 aux_sym_2778 hx hy (m + 2)).1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy := rfl
  have h_step_53698 : AuxNs2713.aux_sym_5290 O x1 aux_sym_2778 hx hy (d (aux_sym_1977 O x1 aux_sym_2778 hx hy (m + 3))) = -2 * ((m + 3 : ℕ) : L) * aux_sym_2778 := by
    rw [hh, map_sub, (h_step_31441 m (fun j hj hjm => hu j hj (by omega))).1, hdx]
    simp only [map_sub, map_mul, map_ofNat, map_natCast, AuxNs2713.aux_eq_lem_12123, hY]
    push_cast; ring
  refine ⟨d, h_step_43160, hdx, hdy, hdl, ?_, ?_, ?_, ?_⟩
  · intro i aux_sym_8999 aux_sym_11024
    rcases i with _ | _ | j
    · omega
    · show d (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) = 2 * ((1 : ℕ) : aux_sym_7019 O x1 aux_sym_2778 hx hy) * aux_sym_10926 O x1 aux_sym_2778 hx hy ∧
        d (aux_sym_10926 O x1 aux_sym_2778 hx hy) = ((1 : ℕ) : aux_sym_7019 O x1 aux_sym_2778 hx hy) * evalDef_4 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)
      rw [hdx, hdy]; push_cast; ring_nf; exact ⟨trivial, trivial⟩
    · obtain ⟨e1, e2, -⟩ := h_step_31441 j (fun j' hj' h_step_12506 => hu j' hj' (by omega))
      rw [AuxNs2713.aux_eq_lem_13668]
      exact ⟨e1, e2⟩
  · apply Subtype.ext
    have : AuxNs2713.aux_sym_5290 O x1 aux_sym_2778 hx hy (aux_sym_1977 O x1 aux_sym_2778 hx hy (m + 3)) = 0 := by
      rw [hh, map_sub, hX, AuxNs2713.aux_eq_lem_5047, sub_self]
    exact this
  · exact h_step_53698
  · rw [ValuationSubring.valuation_eq_one_iff]
    show O.valuation (AuxNs2713.aux_sym_5290 O x1 aux_sym_2778 hx hy (d (aux_sym_1977 O x1 aux_sym_2778 hx hy (m + 3)))) = 1
    obtain ⟨aux_sym_3543, -⟩ := AuxNs2713.aux_eq_lem_149 O (m + 3) hU.1
    rw [h_step_53698, show -2 * ((m + 3 : ℕ) : L) * aux_sym_2778 = -(2 * ((m + 3 : ℕ) : L) * aux_sym_2778) by ring, Valuation.map_neg,
      map_mul, hU.1, hyv, one_mul]

end aux_sym_8266.L
