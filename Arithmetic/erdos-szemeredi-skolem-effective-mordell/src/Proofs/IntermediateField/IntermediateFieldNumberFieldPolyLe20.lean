module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe27
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly50
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace63
public import Proofs.NumberField.NumberFieldPolySubmoduleLe
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace55
public import Proofs.Finset.FinsetCardCoeffDefs
import all Proofs.IntermediateField.IntermediateFieldNumberFieldPlace55

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} {C : AuxNs3311 la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (h : C.AuxNs193 J b)
include hG hs h

theorem AuxNs193.aux_lem_14362 (hT : AuxStruct81) (hd : d ≤ b) (he : X.AuxStruct J e) (aux_sym_5952 : X.size ≤ J)
    (k : AuxNs175 s.σ.g) :
    ∃ (f : Fin (auxDef_6044 s.σ.g k.1) → X.K) (lam : Fin (auxDef_6044 s.σ.g k.1) → ℝ),
      AuxStruct253 (X.aux_sym_4787 k.1) ((C.aux_sym_2690 hT).aux_decl_422 (X.aux_sym_4787 k.1) k.1) ((C.aux_sym_2690 hT).norm s.aux_sym_4591 k.1)
        ((aux_sym_1727^[5] G b : ℕ) * ((discr X.F).natAbs : ℝ) ^ aux_sym_1727^[5] G b) f lam ∧
      ∀ a, X.AuxNs5980 J e (la s.σ.aux_decl_918) k.1 (aux_sym_1727^[5] G b) (f a) ∧ 0 < lam a ∧
        |Real.log (lam a)| ≤ (aux_sym_1727^[5] G b : ℕ) * J := by
  classical
  have hg : 2 ≤ s.σ.g := s.σ.two_le
  have hk := Finset.mem_Icc.1 k.2
  set H := aux_sym_1727^[4] G with h_step_41540
  have hH : aux_sym_8606 H := hG.aux_sym_9103 4
  have aux_sym_10764 : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ H^[n] b → x ≤ aux_sym_1727^[5] G b := fun n hn hx =>
    hG.aux_le_lem_2422 (k := 4) hn hx
  have hGH : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ H b := fun n hn hx =>
    hG.aux_le_lem_8421 (k := 1) (hG.aux_le_lem_498 hn hx) (by norm_num)
  have h_step_45267 : ∀ {i j : ℕ}, i ≤ j → H^[i] b ≤ H^[j] b := fun hij => hH.aux_sym_3857 hij le_rfl
  have h_step_6656 : ∀ {j : ℕ}, 1 ≤ j → H b ≤ H^[j] b := fun hj => hH.aux_sym_3857 (i := 1) hj le_rfl
  have hg0 : s.σ.g ≤ G^[0] b := hs.model.aux_sym_2928
  have hgb : s.σ.g ≤ G^[5] b := hG.aux_sym_224 5 hs.model.aux_sym_2928
  have hdb : d ≤ G^[5] b := hG.aux_sym_224 5 hd
  have hcb : auxDef_3974 s.σ.g ≤ G^[5] b := aux_le_lem_9565 hG (i := 0) hg0
  have aux_sym_8713 : k.1 ≤ G^[5] b := aux_le_lem_1310 hG (i := 0) hg0 k
  obtain ⟨u, hu, hli, h_step_26873⟩ : ∃ u : Fin (auxDef_6044 s.σ.g k.1) → X.K,
      (∀ a, X.AuxNs5980 J e (la s.σ.aux_decl_918) k.1 (G^[5 + 140] b) (u a)) ∧
      LinearIndependent X.F u ∧ Submodule.span X.F (Set.range u) = X.aux_sym_4787 k.1 :=
    aux_sym_2482.AuxNs6201.submodule_lin_indep_eq_of_poly_lem hG hg hgb hdb hcb he (C.aux_sym_4741 (s.σ.base 0)) (C.aux_sym_4741 (s.σ.base 1))
      C.covers (by omega) aux_sym_8713
  have hs0 : s.AuxNs5898 (G^[0] b) := hs
  have hm : auxDef_6044 s.σ.g k.1 ≤ H b := hGH 9 (by norm_num) (aux_le_lem_10246 hG hgb aux_sym_8713)
  have hΦ : Nat.card s.auxDef_1933 ≤ H b := hGH 4 (by norm_num) (hs0.card_le_lem_383 hG)
  have hB : s.aux_sym_4591 ≤ H b := hGH 20 (by norm_num) (hs0.aux_le_lem_10483 hG)
  have hn : s.σ.auxDef_1669 * s.β.d ≤ H b :=
    hGH 4 (by norm_num) (hG.aux_sym_351 (hs.model.aux_le_lem_3215 hG (i := 0)) (hG.aux_sym_224 3 hs.branch.degree))
  have h_step_6777 : k.1 ≤ H b := hGH 5 (by norm_num) aux_sym_8713
  have h_step_37044 : b ≤ H b := hH.aux_sym_582 1 b
  have h_step_25156 : s.σ.auxDef_1669 * s.β.d * (k.1 * s.aux_decl_836) ≤ s.aux_sym_4591 := by
    have hk' : k.1 ≤ 8 * s.σ.auxDef_1669 + 2 := by
      unfold AuxNs38.auxDef_1669
      omega
    have hF : 0 < Fintype.card (auxDef_12251 s.σ.g) := Fintype.card_pos
    unfold AuxNs1294.aux_sym_4591 AuxNs1294.auxDef_3911
    calc s.σ.auxDef_1669 * s.β.d * (k.1 * s.aux_decl_836)
        ≤ (s.σ.auxDef_1669 * s.β.d + 1) * ((8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836) :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right _ hk')
      _ ≤ Fintype.card (auxDef_12251 s.σ.g) * (s.σ.auxDef_1669 * s.β.d + 1) *
          ((8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836) := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hF
  have hdisc : Real.log ((discr X.F).natAbs : ℝ) ≤ max 1 J := by
    have h1 := X.aux_le_lem_6340
    simp only [aux_sym_5167.aux_sym_349.aux_sym_7133] at h1
    rw [Nat.cast_natAbs]
    push_cast
    linarith [le_max_right 1 J]
  have h1 : C.AuxNs193 J (H^[2] b) := h.mono (h_step_37044.trans (h_step_6656 (by norm_num)))
  have hu1 : ∀ a, X.AuxNs5980 J e (la s.σ.aux_decl_918) k.1 (H b) (u a) := fun a =>
    (hu a).mono (hGH 145 (by norm_num) le_rfl)
  have aux_sym_8846 : ∀ (η : s.auxDef_1933) a,
      C.auxDef_11353 J (s.auxDef_10157 η) (H^[2] b) (((C.aux_sym_2690 hT).frame η).triv k.1 (u a)) :=
    fun η a => ((h.mono h_step_37044).triv hG (hs.mono h_step_37044) (s.auxDef_10157 η) η h_step_6777 (hu1 a)).mono
      (hG.aux_le_lem_10429 (k := 3) (l := 4) (i := 1) (by norm_num) le_rfl)
  have h_step_7409 : ∀ h_step_27373 : s.auxDef_1933, Nat.card (Fin (auxDef_6044 s.σ.g k.1)) ≤ H^[2] b := fun _ => by
    rw [Nat.card_fin]; exact hm.trans (h_step_6656 (by norm_num))
  have aux_sym_6778 : ∀ η (γ : Fin (auxDef_6044 s.σ.g k.1) → ℕ), ∑ a, γ a ≤ s.σ.auxDef_1669 * s.β.d →
      (auxDef_6454 X.F J).aux_decl_80.size (((C.aux_sym_2690 hT).frame η).polyTraceDef
        (∏ a, ((C.aux_sym_2690 hT).frame η).triv k.1 (u a) ^ γ a)) ≤ H^[3] b := fun η γ hγ =>
    (h1.prod_le_of_card_lem hG η (κ := Fin (auxDef_6044 s.σ.g k.1)) (h_step_7409 η)
      (aux_sym_8846 η) (fun a => ((C.aux_lem_24653 hT k.1).isBounded η (u a) (hu a).mem).1)
      fun a => ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hγ).trans
        (hn.trans (h_step_6656 (by norm_num)))).trans
      (hG.aux_le_lem_10429 (k := 2) (l := 4) (i := 2) (by norm_num) le_rfl)
  have h3 : ∀ {x : ℕ}, x ≤ H b → x ≤ H^[3] b := fun hx => hx.trans (h_step_6656 (by norm_num))
  obtain ⟨f, lam, P, h_step_23599, hf, hP, aux_sym_6910⟩ := AuxNs6782.matrix_norm_le_of_number_field_lem hG (b := H^[3] b)
    (Φ := s.auxDef_1933) (S := C.aux_sym_2690 hT) (E := X.aux_sym_4787 k.1) (k := k.1) (u := u) (B := s.aux_sym_4591)
    (h3 hΦ) (h3 hm) (h3 hn) (h3 hB) (h3 (by rw [X.finrank_eq]; exact hd.trans h_step_37044)) h_step_25156 hdisc (C.aux_lem_24653 hT k.1) hli h_step_26873 aux_sym_6778
  have hQ : aux_sym_1727^[2] G (H^[3] b) ≤ aux_sym_1727^[5] G b :=
    aux_sym_10764 4 (by norm_num) (hG.aux_le_lem_10429 (k := 2) (l := 4) (i := 3) (by norm_num) le_rfl)
  have hJ1 : 1 ≤ J := X.aux_le_lem_10575.trans aux_sym_5952
  have hD1 : (1 : ℝ) ≤ ((discr X.F).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero X.F)
  refine ⟨f, lam, of_number_field_place_lem_4 h_step_23599 ?_ fun v x => AuxNs6782.norm_le_lem_4 x, fun a => ⟨?_, ?_⟩⟩
  · exact mul_le_mul (by exact_mod_cast hQ) (pow_le_pow_right₀ hD1 hQ)
      (pow_nonneg (zero_le_one.trans hD1) _) (Nat.cast_nonneg _)
  · rw [hf a]
    have h_step_20804 : ∀ c, (auxDef_6454 X.F J).size (P a c) ≤ H^[4] b := fun c =>
      (hP a c).trans (hG.aux_le_lem_10429 (k := 2) (l := 4) (i := 3) (by norm_num) le_rfl)
    refine (aux_sym_2482.AuxNs5980.sum_lem_5 hG (i := 0) (b := H^[4] b)
      (by rw [Nat.card_fin]; exact hm.trans (h_step_6656 (by norm_num))) h_step_20804 fun c => (hu1 c).mono (h_step_6656 (by norm_num))).mono ?_
    refine aux_sym_10764 5 (by norm_num) ?_
    rw [Function.iterate_succ_apply']
    exact (hG.aux_le_lem_498 (n := 2) (by norm_num) le_rfl).trans (hG.aux_sym_4452 1 3 _)
  · obtain ⟨hpos, aux_sym_5417⟩ := aux_sym_6910 a
    refine ⟨hpos, aux_sym_5417.trans ?_⟩
    rw [max_eq_right hJ1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (zero_le_one.trans hJ1)

end AuxNs3311

end aux_sym_5167.aux_sym_3096
