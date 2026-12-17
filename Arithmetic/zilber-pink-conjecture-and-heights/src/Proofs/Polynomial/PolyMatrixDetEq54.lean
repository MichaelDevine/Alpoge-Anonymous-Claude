import Proofs.Metric.ComplexDistFinset2
import Proofs.Matrix.MatrixTraceSubmodule28
import Proofs.General.AuxLeLemmas205
import Proofs.Matrix.MatrixComplexFinsetEq6

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AuxNs5875.aux_sym_235
open Matrix Module aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.L AuxNs1671.D
open aux_sym_6671.aux_sym_2902.AuxNs2056 (aux_sym_74 eq_of_linear_map_lem_29 aux_sym_6412 AuxStruct24)
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_5458 aux_sym_2941 aux_sym_5808 aux_sym_822 aux_sym_345 toR aux_sym_7418)
open aux_sym_4729 (aux_sym_4990)
open aux_sym_3620 (E Le)
open AuxNs893.S (ad aux_sym_255 aux_sym_6979)
attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248

theorem aux_lem_3247 (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) :
    ∀ (f : κ' → κ) (Q : Matrix κ' κ' ℝ) (R : Matrix κ κ ℝ) χ, f.Surjective → aux_sym_7418 c Q (χ ∘ f) →
      (∀ m m', m ⬝ᵥ R *ᵥ m' = t * ((m ∘ f) ⬝ᵥ Q *ᵥ (m' ∘ f))) → aux_sym_7418 (c / (t * ((Fintype.card κ' : ℝ) ^ 2 + 1))) R χ := by
  have aux_sym_5336 : (1 : ℝ) ≤ t * ((Fintype.card κ' : ℝ) ^ 2 + 1) := one_le_mul_of_one_le_of_one_le ht (le_add_of_nonneg_left (by positivity))
  intro f Q R χ s ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ e
  have p : ∀ i, 0 < χ i := s.forall.2 aux_sym_2416
  refine ⟨aux_lem_10768 fun u v => ?_, p, fun i j => ?_, fun m => ?_⟩
  · rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, e, e, dotProduct_mulVec, ← mulVec_transpose, aux_sym_3055, dotProduct_comm]
  · have : c * |(Pi.single i 1 ∘ f) ⬝ᵥ Q *ᵥ (Pi.single j 1 ∘ f)| ≤ ∑ _p : κ', ∑ _q : κ', χ i := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) hc.le).trans ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases u : f a = i <;> by_cases v : f b = j <;> simp [u, v, (p i).le]
      exact u ▸ aux_sym_9490 a b
    rw [show R i j = Pi.single i 1 ⬝ᵥ R *ᵥ Pi.single j 1 by simp, e, abs_mul, abs_of_pos (one_pos.trans_le ht), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans ht), p i]
  · obtain ⟨σ, r⟩ := s.hasRightInverse
    have n : ∀ i, 0 ≤ χ i * m i ^ 2 := fun i => mul_nonneg (p i).le (sq_nonneg _)
    have a1 : ∑ i, χ i * m i ^ 2 ≤ ∑ a, χ (f a) * m (f a) ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨σ, r.injective⟩) fun a => n (f a))
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, r _]
    have a2 := (mul_le_mul_of_nonneg_left a1 hc.le).trans (aux_sym_4648 (m ∘ f))
    have a3 := Finset.sum_nonneg (s := Finset.univ) fun i _ => n i
    rw [e]
    exact (mul_le_mul_of_nonneg_right (div_le_self hc.le aux_sym_5336) a3).trans
      (a2.trans (le_mul_of_one_le_left ((mul_nonneg hc.le a3).trans a2) ht))
theorem card_eq_lem_182 (aux_sym_7098 : aux_sym_9078.aux_sym_9301) {D D' E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : aux_sym_2902.auxDef_688 e) {c : ℝ} (hc : 0 < c) :
    ∀ P P' (η : aux_sym_5527 E.n) y y', η.1 = aux_sym_2902.aux_sym_3452 e P.1 P'.1 → D.aux_sym_22 P c y → D'.aux_sym_22 P' c y' → 
      E.aux_sym_22 η (c / (1 * ((Fintype.card (Fin D.n ⊕ Fin D'.n) : ℝ) ^ 2 + 1))) (aux_sym_2902.aux_sym_297 e y y') := by
  have k := aux_lem_3247 (Fin E.n) (Fin D.n ⊕ Fin D'.n) hc le_rfl
  refine fun P P' η y y' q ⟨m, χ, w⟩ ⟨m', χ', w'⟩ => ⟨(h.2.1 _ _).2 ⟨m, m'⟩, aux_sym_2902.aux_sym_297 e χ χ', k e _ _ _ e.surjective
    ((funext aux_eq_lem_13510 : aux_sym_2902.aux_sym_297 e χ χ' ∘ e = _).symm ▸ ((aux_sym_7098 _ _ c _ χ hc w).2 _ χ' w').2) fun u v => ?_⟩
  obtain ⟨u, u', rfl⟩ := aux_eq_lem_12433 e u
  obtain ⟨v, v', rfl⟩ := aux_eq_lem_12433 e v
  have t : ∀ (A : aux_sym_5046 D.n ℝ) B, (aux_sym_2902.aux_sym_3452 e A B).trace = A.trace + B.trace := fun A B => by
    simp [trace, ← e.sum_comp, aux_eq_lem_5667]
  rw [(funext aux_eq_lem_13510 : aux_sym_2902.aux_sym_297 e u u' ∘ e = _), (funext aux_eq_lem_13510 : aux_sym_2902.aux_sym_297 e v v' ∘ e = _), fromBlocks_mulVec, aux_sym_8406, q,
    aux_sym_2902.AuxStruct26.aux_eq_lem_12761 _ Int.cast_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, aux_sym_8406, aux_lem_31129, h.1, aux_eq_lem_9546,
    aux_sym_2902.AuxStruct26.aux_eq_lem_13952, t]
  ring
theorem card_eq_lem_196 (a : AuxStruct182) {g : ℕ} {D : AuxStruct54} {b : Fin D.n → AuxNs196 g ℤ} {π} (h : aux_sym_6412 D b π) {c₁ : ℝ} (p₁ : 0 < c₁) :
    ∃ P : aux_sym_5527 D.n, (∀ k i, ∃ p q, |P⁻¹.1 k i| = |b i p q|) ∧ ∀ τ ∈ aux_sym_5808 g,
      aux_sym_7418 c₁ (aux_sym_9078.aux_sym_9137 τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) →
        D.aux_sym_22 P (c₁ ^ 2 / ((2 * g + 2) * ((Fintype.card (aux_sym_6975 g × aux_sym_6975 g) : ℝ) ^ 2 + 1))) (π τ) := by
  have k₂ := aux_lem_3247 (Fin D.n) (aux_sym_6975 g × aux_sym_6975 g) (t := 2 * g + 2) (pow_pos p₁ 2) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  obtain ⟨f, P, s, ch, e⟩ := aux_eq_lem_9969 h.toAuxStruct24
  refine ⟨P, fun k i => ?_, fun τ t w => ⟨h.bij.1 t, ?_⟩⟩
  · obtain ⟨⟨p, q⟩, rfl⟩ := s k
    have u : P.1.map (Int.cast : ℤ → ℝ) * P⁻¹.1.map (Int.cast : ℤ → ℝ) = 1 :=
      (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (by rw [P.mul_inv]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
    have := congrFun₂ (e (P⁻¹.1.map Int.cast *ᵥ Pi.single i 1)) p q
    rw [mulVec_mulVec, u, one_mulVec, aux_sym_74, Fintype.linearCombination_apply_single, one_smul, of_apply, mulVec_single_one] at this
    change _ = ((P⁻¹.1 (f (p, q)) i : ℤ) : ℝ) at this
    refine ⟨p, q.swap, Int.cast_injective (α := ℝ) ?_⟩
    rw [Int.cast_abs, Int.cast_abs, ← this]
    rcases q with q | q <;> simp [J, mul_apply, one_apply]
  obtain ⟨χ, q⟩ := ch (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im)
  refine ⟨χ, k₂ f _ _ χ s (q.symm ▸ ((a.G.f.fld_92 _ _ _ _ _ p₁ w).2 _ _ w).1) fun u v => ?_⟩
  have j := (((a.G.f.fld_267 g).1 τ t).1)
  have j' : ∀ X : AuxNs196 g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, J_squared, neg_one_mul]
  rw [aux_sym_8406, aux_lem_31129, trace_eq_lem_20 h.toAuxStruct24, trace_eq_lem_20 h.toAuxStruct24, h.aux_sym_1028, h.aux_sym_1028, show (u ∘ f) ⬝ᵥ _ *ᵥ (v ∘ f) = _ from aux_sym_6806 (of fun p q => u (f (p, q)))
    (of fun p q => v (f (p, q))) _, ← e, ← e, w.1, transpose_mul, aux_eq_lem_13170 (h.aux_sym_2041 _), J_transpose, aux_sym_9078.aux_sym_9137, h.aux_sym_822 τ t]
  rw [h.aux_sym_822 τ t] at j
  generalize aux_sym_74 ℝ b (π τ) = Y at *
  generalize aux_sym_74 ℝ b (_ *ᵥ u) = A
  generalize aux_sym_74 ℝ b (_ *ᵥ v) = B
  have aux_sym_5336 := congrArg (fun X => (A * (X * B)).trace) j
  have aux_sym_5555 := congrArg (fun X => (A * (B * X)).trace) j
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, j', neg_mul, mul_neg, neg_neg, trace_sub, trace_neg, trace_smul,
    smul_neg, smul_eq_mul, one_mul, mul_one] at aux_sym_5336 aux_sym_5555 ⊢
  linear_combination (-(g : ℝ) - 1) * (aux_sym_5336 + aux_sym_5555)

theorem aux_lem_28869 {n x : ℕ} (P : aux_sym_5527 n) (h : ∀ i j, |P⁻¹.1 i j| ≤ (x + 1 : ℕ)) : aux_sym_4990 (n.factorial * (x + 1) ^ n + (x + 1)) P := fun i j => by
  have e : P⁻¹.1.adjugate = P⁻¹.1.det • P.1 := by
    rw [← Matrix.one_mul P⁻¹.1.adjugate, ← P.mul_inv, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have d : |P⁻¹.1.det| = 1 := Int.isUnit_iff_abs_eq.1 ((isUnit_iff_isUnit_det _).1 P⁻¹.isUnit)
  have k := det_le (A := P⁻¹.1.updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := ((x + 1 : ℕ) : ℤ)) fun a b => by
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    · simp
    · simp; positivity
    · exact h a b
  rw [← adjugate_apply, e, Matrix.smul_apply, smul_eq_mul, AbsoluteValue.abs_apply, abs_mul, d, one_mul, Fintype.card_fin, nsmul_eq_mul] at k
  exact ⟨k.trans (by exact_mod_cast Nat.le_add_right _ _), (h i j).trans (by exact_mod_cast Nat.le_add_left _ _)⟩
theorem aux_lem_14130 {n x y : ℕ} {P : aux_sym_5527 n} (h : aux_sym_4990 x P) (l : x ≤ y) : aux_sym_4990 y P := fun i j =>
  (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem aux_le_lem_5137 {D D' E : AuxStruct54} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) {x : ℕ} {A : aux_sym_5046 D.n ℤ} {B : aux_sym_5046 D'.n ℤ} (h : ∀ i j, |A i j| ≤ x)
    (h' : ∀ i j, |B i j| ≤ x) (i j) : |aux_sym_2902.aux_sym_3452 e A B i j| ≤ x := by
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [aux_sym_2902.AuxStruct26.aux_eq_lem_5667]
  rcases i with i | i <;> rcases j with j | j
  exacts [h i j, Int.natCast_nonneg x, Int.natCast_nonneg x, h' i j]

theorem aux_lem_27223 (a : AuxStruct182) (aux_sym_1009 : aux_sym_9078.N.aux_sym_7693) (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) : auxDef_9317 := by
  rintro g r ⟨D, aux_sym_9779, E', _, π, e, s, p⟩ R hg ⟨s1, s2, aux_sym_7098, aux_sym_9858⟩ x m ⟨P, u, v⟩
  obtain ⟨b, rfl, h⟩ := eq_of_linear_map_lem_29 s
  dsimp only at *
  have hR : aux_sym_3620.aux_sym_6058 R := s1.1
  have aux_sym_7579 : 65536 ≤ R := hR
  obtain ⟨c₁, c1, c0, k₁⟩ := aux_sym_9078.aux_lem_20946 g (1 / aux_sym_9078.N.aux_sym_27 g) (by unfold aux_sym_9078.N.aux_sym_27; positivity) (E 1 R) (hR.E 1) (aux_sym_3620.aux_sym_8093 1 hg)
    (by rw [one_div, inv_inv]; exact Nat.cast_le.2 (AuxNs893.S.aux_lem_17724 hR hg))
  rw [aux_sym_3620.aux_eq_lem_9873] at c1
  obtain ⟨P₁, aux_sym_1323, aux_sym_1492⟩ := card_eq_lem_196 a h c0
  have t := (aux_sym_1009 g).2 _ m.2.1
  have A : ∀ {y}, y ≤ R → Le 0 (E 3 R) y := fun l => .aux_decl_256 (aux_sym_3620.aux_sym_8093 3 l)
  have n1 : Le 0 (E 3 R) 1 := .aux_sym_373
  have aux_sym_6544 : Le 0 (E 3 R) 2 := .aux_sym_373
  have up : ∀ {k y}, Le k (E 3 R) y → k ≤ 99 → y ≤ E 9 R := fun l o => aux_sym_3620.up (aux_sym_3620.aux_sym_302 hR (l.mono o))
  have g1 : aux_sym_4990 (E 9 R) P₁ := aux_lem_14130 (aux_lem_28869 (x := R) P₁ fun k i => by
    obtain ⟨p, q, o⟩ := aux_sym_1323 k i
    obtain ⟨Q, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩ := aux_sym_9858 i p q
    rw [aux_sym_2902.AuxNs2056.aux_eq_lem_14652] at aux_sym_4882
    have := (aux_sym_1298 R (algebraMap ℚ ℂ (b i p q)) ⟨Q, aux_sym_9003, aux_sym_6212, aux_sym_2337, (Polynomial.aeval_algebraMap_apply ℂ _ Q).trans
      ((congrArg _ aux_sym_4882).trans (map_zero _))⟩).1
    rw [map_intCast, Complex.norm_intCast] at this
    rw [o]; exact_mod_cast this) (up (ad (aux_sym_255 (A s2.2.1.1).aux_lem_357 (aux_sym_6979 (ad (A le_rfl) n1) (A s2.2.1.1))) (ad (A le_rfl) n1)) (by norm_num))
  have g2 := aux_lem_14130 u (aux_sym_3620.aux_le_lem_6896 9 R)
  have cg : Le 2 (E 3 R) (Fintype.card (aux_sym_6975 g × aux_sym_6975 g)) := (aux_sym_255 (ad (A hg) (A hg)) (ad (A hg) (A hg))).aux_sym_224 (by simp)
  have ce : Le 1 (E 3 R) (Fintype.card (Fin aux_sym_9779.n ⊕ Fin D.n)) := (ad (A s2.2.1.1) (A s1.2.1.1)).aux_sym_224 (by simp)
  have nu := up (aux_sym_255 (aux_sym_255 (aux_sym_6979 (Le.aux_decl_256 (j := 0) le_rfl) aux_sym_6544) (aux_sym_255 (ad (aux_sym_255 aux_sym_6544 (A hg)) aux_sym_6544) (ad (aux_sym_6979 cg aux_sym_6544) n1))) (ad (aux_sym_6979 ce aux_sym_6544) n1)) (by norm_num)
  have aux_sym_2187 := aux_sym_3620.aux_le_lem_6896 3 R
  have k := fun c c0 => card_eq_lem_182 a.G.f.fld_92 p (c := c) c0 P₁ P ⟨aux_sym_2902.aux_sym_3452 e P₁.1 P.1, aux_sym_2902.aux_sym_3452 e P₁⁻¹.1 P⁻¹.1,
    by rw [aux_sym_2902.AuxStruct26.aux_eq_lem_13952, P₁.mul_inv, P.mul_inv, aux_sym_2902.AuxStruct26.aux_eq_lem_6714], by rw [aux_sym_2902.AuxStruct26.aux_eq_lem_13952, P₁.inv_mul, P.inv_mul, aux_sym_2902.AuxStruct26.aux_eq_lem_6714]⟩ (π (aux_sym_2832.aux_sym_358 x.1)) x.2 rfl
  replace aux_sym_1492 := aux_sym_1492 _ t.1 (k₁ _ t).1
  have aux_sym_5791 := aux_sym_3620.aux_le_lem_6896 9 R
  generalize E 3 R = Q at *
  generalize E 9 R = Q' at *
  generalize Fintype.card (aux_sym_6975 g × aux_sym_6975 g) = y at *
  generalize Fintype.card (Fin aux_sym_9779.n ⊕ Fin D.n) = z at *
  have aux_sym_9284 : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  have aux_sym_4884 : (0 : ℝ) < Q' := Nat.cast_pos.2 (by omega)
  have c2 : (0 : ℝ) < 1 / (Q ^ 2 * ((2 * g + 2) * (y ^ 2 + 1))) := by positivity
  refine ⟨_, fun i j => ⟨aux_le_lem_5137 e (fun i j => (g1 i j).1) (fun i j => (g2 i j).1) i j, aux_le_lem_5137 e (fun i j => (g1 i j).2) (fun i j => (g2 i j).2) i j⟩,
    aux_lem_17362 a (by positivity) ?_ (k _ c2 (aux_lem_17362 a c2 ?_ aux_sym_1492) (aux_lem_17362 a c2 ?_ v))⟩
  · rw [one_mul, div_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast nu)
  · rw [← div_div, one_div, ← inv_pow]
    gcongr
    exact inv_le_of_inv_le₀ c0 c1
  · refine one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega)) ?_
    exact_mod_cast aux_sym_2187.trans ((Nat.le_self_pow two_ne_zero Q).trans (Nat.le_mul_of_pos_right _ (by positivity)))
end AuxNs5875.aux_sym_235
