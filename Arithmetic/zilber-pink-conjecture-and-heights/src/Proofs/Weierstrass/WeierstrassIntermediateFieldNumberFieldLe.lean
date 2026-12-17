import Mathlib
import Proofs.General.AuxLemmas606
import Proofs.Weierstrass.WeierstrassMod2
import Proofs.Weierstrass.WeierstrassPolyAlgHom4
import Proofs.Polynomial.PolyMatrixSubmodule2
import Proofs.Weierstrass.WeierstrassPolyMatrix2
import Proofs.Weierstrass.WeierstrassPolyMatrixIff
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq14
import Proofs.Weierstrass.WeierstrassPolyMatrix
import Proofs.Weierstrass.WeierstrassIntermediateFieldPoly
import Proofs.Weierstrass.WeierstrassIntermediateFieldPolyEq2
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly49
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq9
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe7

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.AuxNs5951.WeierstrassIntermediateFieldNs5

open Polynomial WeierstrassCurve.Affine IntermediateField

noncomputable section

theorem le_of_number_field_lem_119 {F : Type} [Field F] [NumberField F] [DecidableEq F] (l : F)
    (C : AddSubgroup (aux_sym_8266.aux_sym_7379 l).toAffine.Point) (i : Fin 6) :
    Height.logHeight₁ (aux_sym_8266.V.auxDef_13820 l C i) ≤ Height.logHeight (aux_sym_8266.V.auxDef_13820 l C) := by
  rw [Height.logHeight₁_eq_logHeight]
  have e : ![aux_sym_8266.V.auxDef_13820 l C i, 1] = aux_sym_8266.V.auxDef_13820 l C ∘ ![i, 0] := by
    funext k
    fin_cases k <;> rfl
  rw [e]
  exact Height.logHeight_comp_le _ _

theorem finrank_log_le_of_number_field_lem_34 {F : Type} [Field F] [NumberField F] (q r : F) :
    Height.logHeight₁ (q ^ 3 / (q ^ 3 - r ^ 2)) ≤
      (Module.finrank ℚ F : ℝ) * Real.log 2 + 6 * Height.logHeight₁ q +
        2 * Height.logHeight₁ r := by
  rw [div_eq_mul_inv]
  have h1 := Height.logHeight₁_mul_le (q ^ 3) (q ^ 3 - r ^ 2)⁻¹
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow] at h1
  have h2 := Height.logHeight₁_sub_le (q ^ 3) (r ^ 2)
  rw [Height.logHeight₁_pow, Height.logHeight₁_pow] at h2
  have hw : (Height.totalWeight F : ℝ) = (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  rw [hw] at h2
  push_cast at h1 h2
  linarith

theorem coeff_eq_lem_151 {aux_sym_1797 : Type} [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797)
    (C : AddSubgroup (aux_sym_8266.aux_sym_7379 l).toAffine.Point) :
    (aux_sym_8266.g l C).coeff 1 = l - 5 * aux_sym_8266.aux_decl_162 l C ∧
      (aux_sym_8266.g l C).coeff 0 = -4 * aux_sym_8266.aux_decl_67 l * aux_sym_8266.aux_decl_162 l C - 7 * aux_sym_8266.aux_decl_177 l C := by
  constructor <;> simp [aux_sym_8266.g, coeff_X, coeff_C, coeff_X_pow]

theorem eq_of_ring_hom_lem_182 {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (aux_sym_8266.aux_sym_7379 l).map φ = aux_sym_8266.aux_sym_7379 (φ l) := by
  ext <;> simp [aux_sym_8266.aux_sym_7379, aux_sym_8266.aux_decl_67]

theorem aux_sym_216 (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (aux_sym_7933 : F)
    (h_step_17229 : algebraMap F ℂ aux_sym_7933 ≠ 0) (aux_sym_2961 : algebraMap F ℂ aux_sym_7933 ≠ 1) (L : PeriodPair)
    (hc : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 (algebraMap F ℂ aux_sym_7933)) = aux_sym_8266.f (algebraMap F ℂ aux_sym_7933))
    (w : ℂ) (N : ℕ) (hN : 0 < N) (h_step_12667 : (N : ℂ) * w ∈ L.lattice)
    (aux_sym_2099 : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : aux_sym_1422.G.complexDef_321 L L' w)
    (aux_sym_8380 : (aux_sym_8266.aux_sym_7379 aux_sym_7933).toAffine.Point)
    (aux_sym_4786 : ∀ m : (aux_sym_8266.aux_sym_7379 aux_sym_7933).toAffine.Point →+ (aux_sym_8266.aux_sym_7379 (algebraMap F ℂ aux_sym_7933)).toAffine.Point,
      (∀ (x y : F) (h : (aux_sym_8266.aux_sym_7379 aux_sym_7933).toAffine.Nonsingular x y),
        ∃ h' : (aux_sym_8266.aux_sym_7379 (algebraMap F ℂ aux_sym_7933)).toAffine.Nonsingular (algebraMap F ℂ x)
          (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
      m aux_sym_8380 = aux_sym_1422.G.complexDef_307 L (algebraMap F ℂ aux_sym_7933) w) :
    aux_sym_8266.aux_decl_372 (aux_sym_1422.P.aux_sym_3518 L') ≤ aux_sym_8266.aux_decl_372 (1728 : ℂ) + Real.log 2 +
      8 * (5 * aux_sym_8266.aux_decl_372 (algebraMap F ℂ aux_sym_7933) + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have : NumberField F := {}
  set ι := algebraMap F ℂ with h_step_29164
  obtain ⟨m, h_step_53098, h_step_37410⟩ := aux_sym_8266.C.aux_lem_3361 F ℂ ι aux_sym_7933
  have h_step_25893 := aux_sym_4786 m h_step_37410
  have hao : addOrderOf (aux_sym_1422.G.complexDef_307 L (ι aux_sym_7933) w) = N := by
    refine (addOrderOf_eq_iff hN).2
      ⟨(aux_sym_1422.G.AuxNs818.aux_lem_13086 (ι aux_sym_7933) L hc w N).1 h_step_12667, fun k hk aux_sym_6142 h => ?_⟩
    exact absurd (aux_sym_2099 k aux_sym_6142 ((aux_sym_1422.G.AuxNs818.aux_lem_13086 (ι aux_sym_7933) L hc w k).2 h)) (not_le.2 hk)
  have h_step_25344 : addOrderOf aux_sym_8380 = N := by
    rw [← addOrderOf_injective m h_step_53098, h_step_25893, hao]
  have h_step_27840 : IsOfFinAddOrder aux_sym_8380 := addOrderOf_pos_iff.1 (h_step_25344 ▸ hN)
  have : Finite (AddSubgroup.zmultiples aux_sym_8380) := h_step_27840.finite_zmultiples
  have h_step_26621 : aux_sym_8266.aux_sym_61 aux_sym_7933 (AddSubgroup.zmultiples aux_sym_8380) = N := by
    unfold aux_sym_8266.aux_sym_61
    rw [Nat.card_zmultiples, h_step_25344]
  have aux_sym_6589 := (aux_sym_8266.F.aux_lem_32996 F ℂ ι aux_sym_7933 m h_step_37410 (AddSubgroup.zmultiples aux_sym_8380)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, h_step_25893] at aux_sym_6589
  have h_step_41376 : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := aux_sym_8266.aux_sym_6392.aux_lem_22098 (ι aux_sym_7933) L L' hc h_step_41376
  rw [aux_sym_1422.G.AuxNs818.eq_of_complex_lem_421 (ι aux_sym_7933) L L' hc w hL'] at h1
  have h_step_6521 : aux_sym_8266.aux_sym_6392.aux_sym_1134 L' (aux_sym_8266.aux_decl_67 (ι aux_sym_7933)) = (aux_sym_8266.g aux_sym_7933 (AddSubgroup.zmultiples aux_sym_8380)).map ι := by
    rw [h1]
    convert aux_sym_6589 using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) h_step_6521
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) h_step_6521
  simp only [coeff_map, (aux_sym_1422.G.AuxNs818.coeff_eq_of_complex_lem_3 L' _).1, (aux_sym_1422.G.AuxNs818.coeff_eq_of_complex_lem_3 L' _).2] at c1 c0
  have ha : aux_sym_8266.aux_decl_67 (ι aux_sym_7933) = ι (aux_sym_8266.aux_decl_67 aux_sym_7933) := by simp [aux_sym_8266.aux_decl_67]
  rw [ha] at c1 c0
  set C0 := AddSubgroup.zmultiples aux_sym_8380 with aux_sym_9176
  obtain ⟨e1, e0⟩ := coeff_eq_lem_151 aux_sym_7933 C0
  rw [e1] at c1
  rw [e0] at c0
  set A := aux_sym_8266.aux_decl_67 aux_sym_7933
  set t1 := aux_sym_8266.aux_decl_162 aux_sym_7933 C0
  set t2 := aux_sym_8266.aux_decl_177 aux_sym_7933 C0
  set G2 : F := 4 * (A ^ 2 / 3 - (aux_sym_7933 - 5 * t1)) with aux_sym_7803
  set aux_sym_8878 : F := 4 * (A ^ 3 / 27 - 4 * (A ^ 2 / 3 - (aux_sym_7933 - 5 * t1)) * A / 12 -
    (-4 * A * t1 - 7 * t2)) with aux_sym_7114
  simp only [map_mul, map_sub, map_neg, map_ofNat] at c1 c0
  have hg2 : L'.g₂ = ι G2 := by
    simp only [aux_sym_7803, map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι aux_sym_8878 := by
    simp only [aux_sym_7114, map_mul, map_sub, map_div₀, map_pow, map_ofNat, map_neg]
    linear_combination (-4) * c0 + (4 * ι A / 3) * c1
  have h_step_27243 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  set q := aux_sym_8266.Q aux_sym_7933 C0 with hq
  set r := aux_sym_8266.R aux_sym_7933 C0 with hr
  have hq' : G2 = 12 * (N : F) ^ 2 * q := by
    rw [hq, aux_sym_8266.Q, h_step_26621, aux_sym_7803]
    field_simp
    ring
  have hr' : aux_sym_8878 = -8 * (N : F) ^ 3 * r := by
    rw [hr, aux_sym_8266.R, h_step_26621, aux_sym_7114]
    field_simp
    ring
  have h_step_6866 : aux_sym_1422.P.aux_sym_3518 L' = 1728 * ι (q ^ 3 / (q ^ 3 - r ^ 2)) := by
    have e : 1728 * G2 ^ 3 / (G2 ^ 3 - 27 * aux_sym_8878 ^ 2) = 1728 * (q ^ 3 / (q ^ 3 - r ^ 2)) := by
      rw [hq', hr']
      have hk : (1728 * (N : F) ^ 6 : F) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ h_step_27243)
      rw [show 1728 * (12 * (N : F) ^ 2 * q) ^ 3 = 1728 * ((1728 * (N : F) ^ 6) * q ^ 3) by ring,
        show (12 * (N : F) ^ 2 * q) ^ 3 - 27 * (-8 * (N : F) ^ 3 * r) ^ 2 =
          (1728 * (N : F) ^ 6) * (q ^ 3 - r ^ 2) by ring, mul_div_assoc,
        mul_div_mul_left _ _ hk]
    unfold aux_sym_1422.P.aux_sym_3518
    rw [hg2, hg3]
    have e' : ι (1728 * G2 ^ 3 / (G2 ^ 3 - 27 * aux_sym_8878 ^ 2)) =
        1728 * ι G2 ^ 3 / (ι G2 ^ 3 - 27 * ι aux_sym_8878 ^ 2) := by
      simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    rw [← e', e, map_mul, map_ofNat]
  have h_step_25735 : aux_sym_7933 ≠ 0 := fun h => h_step_17229 (by rw [h, map_zero])
  have h_step_11198 : aux_sym_7933 ≠ 1 := fun h => aux_sym_2961 (by rw [h, map_one])
  have hV := aux_sym_8266.V.aux_lem_25142 F aux_sym_7933 h_step_25735 h_step_11198 C0
  rw [h_step_26621] at hV
  have hq4 := le_of_number_field_lem_119 aux_sym_7933 C0 4
  have h_step_32667 := le_of_number_field_lem_119 aux_sym_7933 C0 5
  have h_step_21404 : Height.logHeight₁ q ≤ Height.logHeight (aux_sym_8266.V.auxDef_13820 aux_sym_7933 C0) := hq4
  have h_step_34812 : Height.logHeight₁ r ≤ Height.logHeight (aux_sym_8266.V.auxDef_13820 aux_sym_7933 C0) := h_step_32667
  have hz := finrank_log_le_of_number_field_lem_34 q r
  have hd := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.finrank_lt_lem_8 F
  have h_step_46627 : aux_sym_8266.aux_decl_372 (ι (q ^ 3 / (q ^ 3 - r ^ 2))) ≤
      Real.log 2 + 8 * (5 * aux_sym_8266.aux_decl_372 (ι aux_sym_7933) + 25 * Real.log (6 * (N : ℝ))) := by
    rw [aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_lem_32687 F, aux_sym_8266.G.ring_hom_eq_lem_32 F ℂ ι aux_sym_7933]
    rw [div_le_iff₀ hd] at hV ⊢
    nlinarith
  have halg : IsAlgebraic ℚ (ι (q ^ 3 / (q ^ 3 - r ^ 2))) := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (q ^ 3 / (q ^ 3 - r ^ 2))
    exact IntermediateField.isAlgebraic_iff.mp h
  have h1728 : IsAlgebraic ℚ (1728 : ℂ) := isAlgebraic_natCast 1728
  rw [h_step_6866]
  have hm := aux_sym_2662.AuxNs5951.aux_lem_7027 _ _ h1728 halg
  linarith

theorem complex_log_le_lem_3 (l : ℂ) (hl : IsAlgebraic ℚ l) (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1) (L : PeriodPair)
    (hc : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l)
    (w : ℂ) (N : ℕ) (hN : 0 < N) (h_step_12667 : (N : ℂ) * w ∈ L.lattice)
    (aux_sym_2099 : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : aux_sym_1422.G.complexDef_321 L L' w) :
    aux_sym_8266.aux_decl_372 (aux_sym_1422.P.aux_sym_3518 L') ≤ aux_sym_8266.aux_decl_372 (1728 : ℂ) + Real.log 2 +
      8 * (5 * aux_sym_8266.aux_decl_372 l + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have hfin := aux_sym_1422.G.AuxNs818.of_complex_lem_925 l L hc w N hN h_step_12667
  obtain ⟨S, hS, h_step_16026, h_step_37258⟩ : ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧ l ∈ S ∧
      ∀ (x y : ℂ) (h : (aux_sym_8266.aux_sym_7379 l).toAffine.Nonsingular x y),
        aux_sym_1422.G.complexDef_307 L l w = .some x y h → x ∈ S ∧ y ∈ S := by
    cases hT : aux_sym_1422.G.complexDef_307 L l w with
    | zero =>
      refine ⟨{l}, by simpa using hl, by simp, fun x y h e => ?_⟩
      cases e
    | some x y h =>
      have h_step_26621 : addOrderOf (Point.some x y h : (aux_sym_8266.aux_sym_7379 l).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := aux_sym_8266.aux_sym_6392.aux_lem_25525 l hl x y h h_step_26621
      refine ⟨{l, x, y}, ?_, by simp, fun x' y' h' e => ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hl
        · exact hx
        · exact hy
      · cases e
        simp
  obtain ⟨F, hF, hm⟩ := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.intermediate_field_complex_mem_lem_2 S hS
  obtain ⟨aux_sym_7933, rfl⟩ : ∃ aux_sym_7933 : F, algebraMap F ℂ aux_sym_7933 = l := ⟨⟨l, hm l h_step_16026⟩, rfl⟩
  have aux_sym_4786 : ∃ aux_sym_8380 : (aux_sym_8266.aux_sym_7379 aux_sym_7933).toAffine.Point,
      ∀ m : (aux_sym_8266.aux_sym_7379 aux_sym_7933).toAffine.Point →+ (aux_sym_8266.aux_sym_7379 (algebraMap F ℂ aux_sym_7933)).toAffine.Point,
        (∀ (x y : F) (h : (aux_sym_8266.aux_sym_7379 aux_sym_7933).toAffine.Nonsingular x y),
          ∃ h' : (aux_sym_8266.aux_sym_7379 (algebraMap F ℂ aux_sym_7933)).toAffine.Nonsingular (algebraMap F ℂ x)
            (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
        m aux_sym_8380 = aux_sym_1422.G.complexDef_307 L (algebraMap F ℂ aux_sym_7933) w := by
    cases hT : aux_sym_1422.G.complexDef_307 L (algebraMap F ℂ aux_sym_7933) w with
    | zero => exact ⟨0, fun m _ => map_zero m⟩
    | some x y h =>
      obtain ⟨hx, hy⟩ := h_step_37258 x y h hT
      obtain ⟨x0, rfl⟩ : ∃ x0 : F, algebraMap F ℂ x0 = x := ⟨⟨x, hm x hx⟩, rfl⟩
      obtain ⟨aux_sym_3129, rfl⟩ : ∃ aux_sym_3129 : F, algebraMap F ℂ aux_sym_3129 = y := ⟨⟨y, hm y hy⟩, rfl⟩
      have h0 : (aux_sym_8266.aux_sym_7379 aux_sym_7933).toAffine.Nonsingular x0 aux_sym_3129 := by
        refine (WeierstrassCurve.Affine.map_nonsingular (aux_sym_8266.aux_sym_7379 aux_sym_7933).toAffine
          (algebraMap F ℂ).injective x0 aux_sym_3129).1 ?_
        convert h using 2
        exact eq_of_ring_hom_lem_182 (algebraMap F ℂ) aux_sym_7933
      refine ⟨.some x0 aux_sym_3129 h0, fun m hms => ?_⟩
      obtain ⟨h', e⟩ := hms x0 aux_sym_3129 h0
      rw [e]
  obtain ⟨aux_sym_8380, aux_sym_4786⟩ := aux_sym_4786
  exact aux_sym_216 F aux_sym_7933 h_step_17229 aux_sym_2961 L hc w N hN h_step_12667 aux_sym_2099 L' hL' aux_sym_8380 aux_sym_4786

def polyDef_129 : ℤ[X] := 256 * (X ^ 2 - X + 1) ^ 3

def polyDef_183 : ℤ[X] := X ^ 2 * (X - 1) ^ 2

theorem complex_le_lem_38 : ∃ c : ℝ, ∀ x l : ℂ, IsAlgebraic ℚ x →
    256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) → aux_sym_8266.aux_decl_372 l ≤ 7 * aux_sym_8266.aux_decl_372 x + c := by
  refine ⟨(∑ i ∈ Finset.range 7, (Real.log 2 + aux_sym_8266.aux_decl_372 ((polyDef_129.coeff i : ℤ) : ℂ) +
    aux_sym_8266.aux_decl_372 (-((polyDef_183.coeff i : ℤ) : ℂ)))) + Real.log 6, ?_⟩
  intro x l hx he
  set f : ℂ[X] := polyDef_129.map (Int.castRingHom ℂ) - C x * polyDef_183.map (Int.castRingHom ℂ) with hf
  have hcoeff : ∀ i, f.coeff i = ((polyDef_129.coeff i : ℤ) : ℂ) + x * (-((polyDef_183.coeff i : ℤ) : ℂ)) := by
    intro i
    simp only [hf, coeff_sub, coeff_C_mul, coeff_map, eq_intCast]
    ring
  have h_step_51209 : ∀ i, IsAlgebraic ℚ ((polyDef_129.coeff i : ℤ) : ℂ) := fun i => isAlgebraic_intCast _
  have hBi : ∀ i, IsAlgebraic ℚ (-((polyDef_183.coeff i : ℤ) : ℂ)) := fun i => (isAlgebraic_intCast _).neg
  have h_step_37878 : ∀ i, IsAlgebraic ℚ (f.coeff i) := by
    intro i
    rw [hcoeff]
    exact (h_step_51209 i).add (hx.mul (hBi i))
  have h_step_12049 : f.eval 0 = 256 := by
    simp [hf, polyDef_129, polyDef_183]
  have aux_sym_706 : f ≠ 0 := by
    intro h
    rw [h, eval_zero] at h_step_12049
    norm_num at h_step_12049
  have h_step_5148 : f.eval l = 0 := by
    simp only [hf, polyDef_129, polyDef_183, eval_sub, eval_mul, eval_C, eval_map, eval₂_mul, eval₂_pow,
      eval₂_add, eval₂_sub, eval₂_X, eval₂_one, eval₂_ofNat]
    linear_combination he
  have hA : polyDef_129.natDegree ≤ 6 := by
    unfold polyDef_129
    compute_degree
  have hB : polyDef_183.natDegree ≤ 6 := by
    unfold polyDef_183
    compute_degree
    norm_num
  have aux_sym_8921 : f.natDegree ≤ 6 := by
    rw [hf]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hA)
      ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hB)))
  have aux_sym_5102 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.poly_log_le_of_complex_lem f aux_sym_706 h_step_37878 l h_step_5148
  have h_step_12338 : ∀ i, aux_sym_8266.aux_decl_372 (f.coeff i) ≤ aux_sym_8266.aux_decl_372 x + (Real.log 2 +
      aux_sym_8266.aux_decl_372 ((polyDef_129.coeff i : ℤ) : ℂ) + aux_sym_8266.aux_decl_372 (-((polyDef_183.coeff i : ℤ) : ℂ))) := by
    intro i
    rw [hcoeff]
    have h1 := aux_sym_2662.AuxNs5951.aux_lem_3116 _ _ (h_step_51209 i) (hx.mul (hBi i))
    have h2 := aux_sym_2662.AuxNs5951.aux_lem_7027 _ _ hx (hBi i)
    linarith
  have hsum : ∑ i ∈ Finset.range (f.natDegree + 1), aux_sym_8266.aux_decl_372 (f.coeff i) ≤
      ∑ i ∈ Finset.range 7, aux_sym_8266.aux_decl_372 (f.coeff i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_7207 _ (h_step_37878 i))
  have h_step_10244 := Finset.sum_le_sum (s := Finset.range 7) (fun i _ => h_step_12338 i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h_step_10244
  have aux_sym_5417 : Real.log (f.natDegree : ℝ) ≤ Real.log 6 := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast aux_sym_8921)
  push_cast at h_step_10244
  linarith

end

end aux_sym_2662.AuxNs5951.WeierstrassIntermediateFieldNs5

namespace aux_sym_2662.AuxNs5951

theorem aux_lem_14760 : aux_sym_2662.AuxNs5951.AuxNs138 := by
  obtain ⟨c1, hc1⟩ := aux_sym_2662.AuxNs5951.WeierstrassIntermediateFieldNs5.complex_le_lem_38
  set c0 := aux_sym_8266.aux_decl_372 (1728 : ℂ) + Real.log 2 + 40 * c1 + 200 * Real.log 6 with hc0
  refine ⟨280 + |c0|, by positivity, ?_⟩
  rintro N x y ⟨τ, τ', hτ', rfl, rfl⟩ hx
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have h_step_16341 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨aux_sym_849, hF0, hm0⟩ := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.intermediate_field_complex_mem_lem_2 {aux_sym_1422.aux_sym_8934 τ} (by simpa using hx)
  obtain ⟨l, h_step_17229, aux_sym_2961, hlj, F', -, h_step_26743, hF', -⟩ :=
    aux_sym_1422.G.aux_lem_10538 aux_sym_849 hF0 (aux_sym_1422.aux_sym_8934 τ) (hm0 _ (by simp))
  have h_step_38520 : IsAlgebraic ℚ l := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨l, h_step_26743⟩ : F')
    exact IntermediateField.isAlgebraic_iff.mp h
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = aux_sym_1422.aux_sym_8934 τ * (l ^ 2 * (l - 1) ^ 2) := by
    rw [aux_sym_1422.G.AuxNs818.of_complex_lem_535] at hlj
    have hd : l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h_step_17229) (pow_ne_zero _ (sub_ne_zero.mpr aux_sym_2961))
    rw [← hlj, div_mul_cancel₀ _ hd]
  obtain ⟨L, -, hc⟩ := aux_sym_8266.aux_sym_6392.aux_lem_24018 l h_step_17229 aux_sym_2961
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : aux_sym_1422.P.aux_sym_3518 (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ hτ) = aux_sym_1422.aux_sym_8934 τ := by
    rw [aux_sym_1422.G.AuxNs818.eq_of_complex_lem_715, div_one, aux_sym_1422.complex_eq_lem_22]
  have h_step_316 : aux_sym_1422.P.aux_sym_3518 L = aux_sym_1422.aux_sym_8934 τ := (aux_sym_1422.J.aux_lem_24236.2.1 L l hc).trans hlj
  obtain ⟨s, hs, h_step_3799⟩ := aux_sym_1422.J.aux_lem_24236.2.2 _ L (hj0.trans h_step_316.symm)
  have aux_sym_6271 : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ hτ).lattice : Set ℂ) := by
      rw [h_step_3799]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s h_step_16341
  have h_step_12667 : (N : ℂ) * (s / N) ∈ L.lattice := (aux_sym_6271 _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have aux_sym_2099 : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk h_step_20801
    obtain ⟨m, n, e⟩ := (aux_sym_6271 _).1 h_step_20801
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have aux_sym_7858 : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := aux_sym_1422.J.AuxNs2599.eq_zero_of_complex_lem_110 τ aux_sym_7858
    have hk' : (k : ℤ) = N * m := by linarith
    have h_step_55697 : (0 : ℤ) < N := by exact_mod_cast hN
    have h_step_49685 : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := aux_sym_8266.aux_sym_6392.AuxNs4934.complex_iff_lem_79 L (s / N) N hN h_step_12667
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have h_step_52295 : (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (aux_sym_6271 _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (aux_sym_6271 _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have h_step_16498 : aux_sym_1422.P.aux_sym_3518 L' = aux_sym_1422.aux_sym_8934 τ' := by
    rw [← aux_sym_1422.G.AuxNs818.aux_eq_lem_8270 _ _ h_step_52295, aux_sym_1422.G.AuxNs818.eq_of_complex_lem_715, hq, aux_sym_1422.complex_eq_lem_22]
  have hb := aux_sym_2662.AuxNs5951.WeierstrassIntermediateFieldNs5.complex_log_le_lem_3 l h_step_38520 h_step_17229 aux_sym_2961 L hc (s / N) N hN h_step_12667 aux_sym_2099 L' hL'
  rw [h_step_16498] at hb
  have hlh := hc1 _ l hx he
  have h_step_51443 := aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs37.aux_le_lem_7207 _ hx
  have h_step_33088 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h_step_7659 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log N :=
    Real.log_mul (by norm_num) (by exact_mod_cast hN.ne')
  rw [h_step_7659] at hb
  have habs := le_abs_self c0
  have aux_sym_5336 : 0 ≤ |c0| * aux_sym_8266.aux_decl_372 (aux_sym_1422.aux_sym_8934 τ) := mul_nonneg (abs_nonneg _) h_step_51443
  have aux_sym_5555 : 0 ≤ |c0| * Real.log (N : ℝ) := mul_nonneg (abs_nonneg _) h_step_33088
  have aux_sym_4200 : (280 + |c0|) * (aux_sym_8266.aux_decl_372 (aux_sym_1422.aux_sym_8934 τ) + Real.log (N : ℝ) + 1) =
      280 * aux_sym_8266.aux_decl_372 (aux_sym_1422.aux_sym_8934 τ) + 280 * Real.log (N : ℝ) + 280 + |c0| * aux_sym_8266.aux_decl_372 (aux_sym_1422.aux_sym_8934 τ) +
        |c0| * Real.log (N : ℝ) + |c0| := by ring
  rw [aux_sym_4200]
  linarith

end aux_sym_2662.AuxNs5951
