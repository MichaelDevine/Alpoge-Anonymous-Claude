module
public import Proofs.NumberField.NumberFieldMvpolyMatrix82
public import Proofs.NumberField.NumberFieldDerivationMvpoly30
public import Proofs.General.AuxLeLemmas21
public import Proofs.Norm.NormMod3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq42
public import Proofs.MvPolynomial.MvpolyMatrixDetEq37
import Proofs.MvPolynomial.MvpolyFinsetFinsuppEq4
import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037 AuxNs3499

private theorem aux_le_lem_6803 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g r n m : ℕ} (hr : r + 1 ≤ m)
    (hg : g ≤ m) (hn : n ≤ r) : ((r + 2) * 2 ^ (g + 1)) ^ n ≤ G^[2] m ∧ g * n ≤ G^[2] m := by
  have h1 : (r + 2) * 2 ^ (g + 1) ≤ G^[1] m := by
    calc (r + 2) * 2 ^ (g + 1) ≤ (m + 2) * (m + 2) ^ (m + 1) :=
          Nat.mul_le_mul (by omega)
            ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (m + 2) ^ (m + 2) := by ring
      _ ≤ G^[1] m := hG.2 m
  have h2 : n ≤ G^[1] m := (by omega : n ≤ m).trans (hG.aux_sym_582 1 m)
  exact ⟨hG.aux_sym_32 h1 h2, hG.aux_sym_351 (hg.trans (hG.aux_sym_582 1 m)) h2⟩

section AuxNs6080
variable {r : ℕ} {B : Finset (Fin (r + 1))} {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k]
  {θ : k} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ}

open Classical in
private theorem AuxNs6080.finset_lem_81 (hG : aux_sym_8606 G) (h_step_53332 : AuxNs32.AuxNs263 G)
    (aux_sym_5538 : AuxNs6080 G θ ρ μ qs e z o B m₀) (hrm : r + 1 ≤ aux_sym_5538.m) :
    Field.AuxNs1384 (G^[11] aux_sym_5538.m) (fun t : aux_sym_5538.T => aux_sym_5538.w t)
      ((Finset.univ.image fun p : Fin aux_sym_5538.Z.n × aux_sym_4987 r B => aux_sym_5538.Z.D p.1 (aux_sym_5538.w p.2)) ∪
        Finset.univ.image fun b' : B => (aux_sym_5538.w (aux_sym_4987.aux_decl_265 b'))⁻¹) := by
  classical
  let E : AuxNs1828 := { K := aux_sym_5538.Z.K, τ := aux_sym_5538.T, y := fun t => aux_sym_5538.w t, indep := aux_sym_5538.indep }
  have aux_sym_2965 : ∀ i, aux_sym_9536 (G aux_sym_5538.m) E.y (aux_sym_5538.w i) := aux_sym_5538.size
  have hn := aux_sym_5538.aux_sym_9024
  have h_step_41736 : ∀ c : ℤ, c.natAbs ≤ 1 → aux_sym_9536 (G^[2] aux_sym_5538.m) E.y (c : aux_sym_5538.Z.K) :=
    fun c hc => h_step_53332.aux_sym_5779.aux_lem_279 (aux_sym_2965 aux_sym_4987.aux_sym_153) c (hc.trans Nat.one_le_two_pow)
  have hcard : Fintype.card E.τ ≤ G^[2] aux_sym_5538.m :=
    (aux_sym_5538.card_le_lem_142.trans (by omega)).trans (hG.aux_sym_582 2 aux_sym_5538.m)
  have hD : ∀ j i, aux_sym_9536 (G^[3] aux_sym_5538.m) E.y (aux_sym_5538.Z.D j (aux_sym_5538.w i)) := by
    intro j i
    refine h_step_53332.aux_decl_81 E (G^[2] aux_sym_5538.m) (aux_sym_5538.Z.D j) (aux_sym_5538.w i) ⟨hcard, hcard, fun t => ?_⟩
      ((aux_sym_2965 i).mono
        (show G^[1] aux_sym_5538.m ≤ G^[2] aux_sym_5538.m from hG.aux_sym_3857 (by norm_num) le_rfl))
    have h := aux_sym_5538.dual j (aux_sym_5538.free.symm t)
    rw [Equiv.apply_symm_apply] at h
    change aux_sym_9536 _ _ (aux_sym_5538.Z.D j (aux_sym_5538.w t.1))
    rw [h]
    split_ifs
    · exact_mod_cast h_step_41736 1 (by simp)
    · exact_mod_cast h_step_41736 0 (by simp)
  have hinv : ∀ b' : B, aux_sym_9536 (G^[2] aux_sym_5538.m) E.y (aux_sym_5538.w (aux_sym_4987.aux_decl_265 b'))⁻¹ := fun b' =>
    h_step_53332.aux_sym_5779.aux_decl_130 (aux_sym_2965 (aux_sym_4987.aux_decl_265 b'))
  refine ⟨?_, fun x hx => ?_⟩
  · have hB : B.card ≤ r + 1 := (Finset.card_le_univ B).trans (by simp)
    calc _ ≤ _ := Finset.card_union_le _ _
      _ ≤ aux_sym_5538.Z.n * Fintype.card (aux_sym_4987 r B) + B.card := by
          gcongr
          · exact Finset.card_image_le.trans (by simp)
          · exact Finset.card_image_le.trans (by simp)
      _ ≤ aux_sym_5538.m * (1 + (aux_sym_5538.m + (aux_sym_5538.m * aux_sym_5538.m + (aux_sym_5538.m * aux_sym_5538.m + aux_sym_5538.m)))) + aux_sym_5538.m := by
          rw [card_lem_19]
          gcongr <;> omega
      _ ≤ (aux_sym_5538.m + 1) ^ 4 := by nlinarith [Nat.zero_le aux_sym_5538.m]
      _ ≤ G^[3] aux_sym_5538.m := hG.aux_sym_32 (by have := hG.aux_le_lem_9459 2 aux_sym_5538.m; omega)
          ((by norm_num : 4 ≤ 1000).trans (hG.aux_le_lem_4309 aux_sym_5538.m))
      _ ≤ G^[11] aux_sym_5538.m := hG.aux_sym_3857 (by norm_num) le_rfl
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨⟨j, i⟩, -, rfl⟩ := Finset.mem_image.mp hx
    exact (hD j i).mono (hG.aux_sym_3857 (by norm_num) le_rfl)
  · obtain ⟨b', -, rfl⟩ := Finset.mem_image.mp hx
    exact (hinv b').mono (hG.aux_sym_3857 (by norm_num) le_rfl)

open Classical in
private theorem AuxNs6080.alg_hom_aeval_ne_zero_lem_2 (hG : aux_sym_8606 G) {g : ℕ} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : AuxNs2798 ρ)
    (h_step_36346 : ∀ a b l, ∃ Q, aux_sym_388 g Q ∧ aux_sym_9076 θ Q = ω.c a b l) (hq : aux_sym_388 g qs)
    (hs : (aux_sym_9076 θ qs).IsHomogeneous e) (aux_sym_2965 : aeval z (aux_sym_9076 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (aux_sym_5538 : AuxNs6080 G θ ρ μ qs e z o B m₀) (hgm : g ≤ aux_sym_5538.m)
    (hrm : r + 1 ≤ aux_sym_5538.m) (hn : aux_sym_5538.Z.n ≤ r) (φ : aux_sym_5167.V.AuxStruct13 aux_sym_5538.Z.K F) (h_step_49849 : z o ≠ 0)
    (hD : ∀ j i, aux_sym_5538.Z.D j (aux_sym_5538.w i) ∈ φ.A) (hinv : ∀ b' : B, (aux_sym_5538.w (aux_sym_4987.aux_decl_265 b'))⁻¹ ∈ φ.A)
    (hw : ∀ i, aux_sym_5538.w i ∈ φ.A ∧ φ.val (aux_sym_5538.w i) = mvpolyAlgHomOptionDef θ qs e z o i)
    (v : AbsoluteValue F ℝ) (b : Fin (r + 1)) (hvb : ∀ b', v (z b') ≤ v (z b)) :
    ∃ I : Fin aux_sym_5538.Z.n → aux_sym_4987 r B, matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ I ≠ 0 ∧
      numberFieldMvpolyISupDef aux_sym_5538.Z ω (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e φ v b ≤
        (if IsNonarchimedean v then 1 else (G^[2] aux_sym_5538.m : ℝ)) *
          max 1 (v (algebraMap k F θ)) ^ (G^[2] aux_sym_5538.m) * v (matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ I) ∧
      (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = b ∧
          (I t = aux_sym_4987.aux_decl_310 l b' ∨ I t = aux_sym_4987.shift l b')) ∨
        ∃ b' : B, b'.1 = b ∧ I t = aux_sym_4987.aux_decl_265 b') ∧
      (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (aux_sym_5538.w (I t))) = 1 ∨
        ∃ b' : B, I t = aux_sym_4987.aux_decl_265 b' ∧ v (φ.val (aux_sym_5538.w (I t))) ≤ 1) := by
  have hzb : z b ≠ 0 := fun h =>
    h_step_49849 (v.eq_zero.mp (le_antisymm (by simpa [h] using hvb o) (v.nonneg _)))
  set b' : B := ⟨b, (hB b).2 hzb⟩ with hb'
  have h_step_29888 : aux_sym_5538.Z.ξ b ≠ 0 := aux_sym_5538.aux_ne_zero_lem_1091 b'
  have h_step_19679 : ∀ l, φ.val (aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b')) = z l / z b := fun l => by
    rw [(hw _).2]
    change (z l / z o) / (z b / z o) = z l / z b
    field_simp
  have h_step_508 : ∀ l, v (z l / z b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hvb l) (v.nonneg _)
  have h_step_51234 : φ.val (aux_sym_5538.w (aux_sym_4987.aux_decl_265 b')) ≠ 0 := by
    have hσ := hs.aeval_eq_of_mvpoly_lem_2 (z o)⁻¹ z
    rw [show (fun i => (z o)⁻¹ * z i) = fun l => z l / z o from funext fun i => by ring] at hσ
    rw [(hw _).2]
    change aeval (fun l => z l / z o) (aux_sym_9076 θ qs) / (z b / z o) ^ e ≠ 0
    rw [hσ]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_step_49849)) aux_sym_2965)
      (pow_ne_zero _ (div_ne_zero hzb h_step_49849))
  let U : Option (Fin (r + 1)) → aux_sym_4987 r B := fun κ => κ.elim (aux_sym_4987.aux_decl_265 b') fun l =>
    if v (z l / z b) = 1 then aux_sym_4987.aux_decl_310 l b' else aux_sym_4987.shift l b'
  have hU : ∀ l, (φ.val (aux_sym_5538.w (U (some l))) ≠ 0 ∧ v (φ.val (aux_sym_5538.w (U (some l)))) ≤ 2 ∧
      (IsNonarchimedean v → v (φ.val (aux_sym_5538.w (U (some l)))) = 1)) ∧
      ∀ j, aux_sym_5538.Z.D j (aux_sym_5538.w (U (some l))) = aux_sym_5538.Z.D j (aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b')) := by
    intro l
    by_cases h : v (z l / z b) = 1
    · simp only [U, Option.elim, h, ↓reduceIte, h_step_19679]
      exact ⟨⟨fun h0 => by simp [h0] at h, by linarith, fun _ => trivial⟩, fun _ => trivial⟩
    · simp only [U, Option.elim, h, ↓reduceIte, aux_sym_5538.aux_eq_lem_15344, map_add,
        Derivation.map_one_eq_zero, zero_add]
      have h_step_45126 : φ.val (1 + aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b')) = 1 + z l / z b := by
        have := (aux_sym_10227 φ (fun _ : Unit => aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b')) (fun _ => (hw _).1)
          (1 + X ())).2
        simpa [h_step_19679] using this
      rw [h_step_45126]
      refine ⟨⟨fun h0 => h ?_, ?_, fun aux_sym_6589 => le_antisymm ?_ ?_⟩, fun _ => trivial⟩
      · rw [show z l / z b = -1 by linear_combination h0, map_neg_eq_map, map_one]
      · exact (v.add_le 1 _).trans (by rw [map_one]; linarith [h_step_508 l])
      · exact (aux_sym_6589 1 _).trans (max_le (map_one v).le (h_step_508 l))
      · have h1 := aux_sym_6589 (1 + z l / z b) (-(z l / z b))
        rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h1
        exact (le_max_iff.mp h1).resolve_right (not_le.mpr (lt_of_le_of_ne (h_step_508 l) h))
  let V : Option (Fin (r + 1)) → Fin aux_sym_5538.Z.n → F := fun κ j =>
    φ.val (aux_sym_5538.Z.D j (aux_sym_5538.w (U κ))) / φ.val (aux_sym_5538.w (U κ))
  have h_step_23171 : ∀ L : Fin aux_sym_5538.Z.n → Option (Fin (r + 1)),
      matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ (U ∘ L) = (Matrix.of fun i j => V (L i) j).det := fun L => by
    rw [matrixDetDef_8, ← Matrix.det_transpose]
    rfl
  have h_step_12366 : ∀ l j, φ.val (aux_sym_5538.Z.D j (aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b'))) =
      φ.val (aux_sym_5538.w (U (some l))) * V (some l) j := fun l j => by
    simp only [V]
    rw [(hU l).2 j]
    field_simp [(hU l).1.1]
  have h_step_46535 : ∀ l, aux_sym_5538.Z.ξ l ∈ φ.A := fun l => aux_sym_5538.fld_1064 l ▸ (hw _).1
  have hex : ∃ L : Fin aux_sym_5538.Z.n → Option (Fin (r + 1)), matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ (U ∘ L) ≠ 0 := by
    have hlt : ∀ t : Fin aux_sym_5538.Z.n, ∃ l, aux_sym_4987.aux_sym_271 l = ((aux_sym_5538.free t : aux_sym_5538.T) : aux_sym_4987 r B) :=
      fun t => by
        obtain ⟨l, -, hl⟩ := Finset.mem_image.mp (aux_sym_5538.fld_325 (aux_sym_5538.free t).2)
        exact ⟨l, hl⟩
    choose lt hlt using hlt
    have hK : ∀ l j, aux_sym_5538.Z.D j (aux_sym_5538.Z.ξ l) = aux_sym_5538.Z.ξ b * aux_sym_5538.Z.D j (aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b')) -
        aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b') * aux_sym_5538.Z.ξ b ^ 2 * aux_sym_5538.Z.D j (aux_sym_5538.w (aux_sym_4987.aux_decl_310 o b')) := by
      intro l j
      have h1 := congrArg (aux_sym_5538.Z.D j) (aux_sym_5538.aux_eq_lem_3612 l b')
      have h2 := congrArg (aux_sym_5538.Z.D j) (aux_sym_5538.aux_eq_lem_3612 o b')
      have h3 := aux_sym_5538.aux_eq_lem_3612 o b'
      rw [aux_sym_5538.aux_eq_lem_16306] at h2 h3
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1 h2
      rw [Derivation.map_one_eq_zero] at h2
      linear_combination (-1 : aux_sym_5538.Z.K) * h1 + (aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b') * aux_sym_5538.Z.ξ b) * h2 -
        (aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b') * aux_sym_5538.Z.D j (aux_sym_5538.Z.ξ b)) * h3
    let γ : Fin aux_sym_5538.Z.n → Option (Fin (r + 1)) → F := fun t κ => κ.elim 0 fun l =>
      φ.val (aux_sym_5538.w (U (some l))) * ((if l = lt t then φ.val (aux_sym_5538.Z.ξ b) else 0) -
        if l = o then φ.val (aux_sym_5538.w (aux_sym_4987.aux_decl_310 (lt t) b')) * φ.val (aux_sym_5538.Z.ξ b) ^ 2 else 0)
    have aux_sym_10077 : (Matrix.of fun t j => ∑ κ, γ t κ * V κ j) = 1 := by
      ext t j
      rw [Matrix.one_apply, Matrix.of_apply, Fintype.sum_option]
      have aux_sym_1515 := aux_sym_10227 φ ![aux_sym_5538.Z.ξ b, aux_sym_5538.Z.D j (aux_sym_5538.w (aux_sym_4987.aux_decl_310 (lt t) b')),
        aux_sym_5538.w (aux_sym_4987.aux_decl_310 (lt t) b'), aux_sym_5538.Z.D j (aux_sym_5538.w (aux_sym_4987.aux_decl_310 o b'))]
        (fun i => by fin_cases i <;> simp [h_step_46535, hD, (hw _).1]) (X 0 * X 1 - X 2 * X 0 ^ 2 * X 3)
      simp only [map_sub, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at aux_sym_1515
      have h_step_31574 : aux_sym_5538.Z.D j (aux_sym_5538.Z.ξ (lt t)) = if j = t then 1 else 0 := by
        rw [← aux_sym_5538.fld_1064, hlt t]
        exact aux_sym_5538.dual j t
      rw [← hK, h_step_31574] at aux_sym_1515
      have hsum : ∑ l, γ t (some l) * V (some l) j = φ.val (aux_sym_5538.Z.ξ b) *
          φ.val (aux_sym_5538.Z.D j (aux_sym_5538.w (aux_sym_4987.aux_decl_310 (lt t) b'))) -
          φ.val (aux_sym_5538.w (aux_sym_4987.aux_decl_310 (lt t) b')) * φ.val (aux_sym_5538.Z.ξ b) ^ 2 *
            φ.val (aux_sym_5538.Z.D j (aux_sym_5538.w (aux_sym_4987.aux_decl_310 o b'))) := by
        have hl : ∀ l, γ t (some l) * V (some l) j =
            ((if l = lt t then φ.val (aux_sym_5538.Z.ξ b) else 0) -
              if l = o then φ.val (aux_sym_5538.w (aux_sym_4987.aux_decl_310 (lt t) b')) * φ.val (aux_sym_5538.Z.ξ b) ^ 2
              else 0) * φ.val (aux_sym_5538.Z.D j (aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b'))) := fun l => by
          simp only [γ, Option.elim]
          rw [h_step_12366]
          ring
        simp only [hl, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [hsum, ← aux_sym_1515.2]
      simp only [γ, Option.elim, zero_mul, zero_add]
      by_cases h : t = j
      · simp [h, φ.aux_lem_319]
      · simp [h, Ne.symm h, φ.aux_sym_290]
    have aux_sym_6395 := congrArg Matrix.det aux_sym_10077
    rw [matrix_det_lem_39, Matrix.det_one] at aux_sym_6395
    obtain ⟨L, -, hL⟩ := Finset.exists_ne_zero_of_sum_ne_zero (aux_sym_6395 ▸ one_ne_zero)
    exact ⟨L, (h_step_23171 L).symm ▸ right_ne_zero_of_mul hL⟩
  obtain ⟨L₀, h_step_39855⟩ := Finite.exists_max fun L : Fin aux_sym_5538.Z.n → Option (Fin (r + 1)) =>
    v (matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ (U ∘ L))
  have hmax : ∀ L : Fin aux_sym_5538.Z.n → Option (Fin (r + 1)),
      v (Matrix.of fun i j => V (L i) j).det ≤ v (matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ (U ∘ L₀)) :=
    fun L => h_step_23171 L ▸ h_step_39855 L
  have aux_sym_8036 : matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ (U ∘ L₀) ≠ 0 := fun h0 => by
    obtain ⟨L, hL⟩ := hex
    have := h_step_39855 L
    rw [h0, map_zero] at this
    exact hL (v.eq_zero.mp (le_antisymm this (v.nonneg _)))
  choose aux_sym_10966 h_step_36767 aux_sym_9943 using h_step_36346
  set N := max 1 (v (algebraMap k F θ)) with hN
  have hN1 : 1 ≤ N := le_max_left _ _
  let h_step_39685 : Option (Fin (r + 1)) → aux_sym_4987 r B := fun o' =>
    o'.elim aux_sym_4987.aux_sym_153 fun l => aux_sym_4987.aux_decl_310 l b'
  let coef : Fin ω.g → Fin (r + 1) → aux_sym_5538.Z.K := fun a l =>
    aeval (fun o' => aux_sym_5538.w (h_step_39685 o')) (aux_sym_10966 a b l)
  have h_step_26473 : ∀ l, aux_sym_5538.Z.ξ l / aux_sym_5538.Z.ξ b = aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b') := fun l =>
    (eq_div_of_mul_eq h_step_29888 (aux_sym_5538.aux_eq_lem_3612 l b')).symm
  have h_step_36023 : ∀ a l, aeval (fun l' => aux_sym_5538.Z.ξ l' / aux_sym_5538.Z.ξ b) (ω.c a b l) = coef a l :=
    fun a l => by
      rw [← aux_sym_9943, aeval_of_mvpoly_lem_96]
      congr 2
      funext o'
      cases o' with
      | none => exact aux_sym_5538.alg_hom_fld_21.symm
      | some l' => exact h_step_26473 l'
  have h_step_8070 : ∀ a l, coef a l ∈ φ.A ∧ v (φ.val (coef a l)) ≤ 2 ^ g * N ^ g ∧
      (IsNonarchimedean v → v (φ.val (coef a l)) ≤ N ^ g) := fun a l => by
    obtain ⟨hm, aux_sym_6589⟩ := aux_sym_10227 φ (fun o' => aux_sym_5538.w (h_step_39685 o')) (fun o' => (hw _).1) (aux_sym_10966 a b l)
    refine ⟨hm, ?_⟩
    rw [aux_sym_6589]
    refine aeval_le_of_mvpoly_lem_17 v (h_step_36767 a b l) _ hN1 fun o' => ?_
    cases o' with
    | none => exact (congrArg v ((hw _).2)).le.trans (le_max_right _ _)
    | some l' => exact (congrArg v (h_step_19679 l')).le.trans ((h_step_508 l').trans hN1)
  let β : Fin ω.g → Option (Fin (r + 1)) → F := fun a κ => κ.elim 0 fun l =>
    φ.val (coef a l) * φ.val (aux_sym_5538.w (U (some l)))
  let A : ℝ := (if IsNonarchimedean v then 1 else 2 ^ (g + 1)) * N ^ g
  have hA1 : 1 ≤ A := by
    simp only [A]
    split_ifs
    · simpa using one_le_pow₀ hN1
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hN1)
  have hβ : ∀ a κ, v (β a κ) ≤ A := fun a κ => by
    cases κ with
    | none => simpa [β] using zero_le_one.trans hA1
    | some l =>
      simp only [β, Option.elim, map_mul, A]
      have hc := h_step_8070 a l
      have hu := (hU l).1
      split_ifs with aux_sym_6589
      · rw [hu.2.2 aux_sym_6589, mul_one, one_mul]
        exact hc.2.2 aux_sym_6589
      · calc v (φ.val (coef a l)) * v (φ.val (aux_sym_5538.w (U (some l)))) ≤ (2 ^ g * N ^ g) * 2 :=
            mul_le_mul hc.2.1 hu.2.1 (v.nonneg _) (by positivity)
          _ = 2 ^ (g + 1) * N ^ g := by ring
  have hW : ∀ a j, numberFieldMvpolyDef_13 aux_sym_5538.Z ω a j ∈ φ.A ∧
      φ.val (numberFieldMvpolyDef_13 aux_sym_5538.Z ω a j) = ∑ κ, β a κ * V κ j := by
    intro a j
    have aux_sym_4336 : numberFieldMvpolyDef_13 aux_sym_5538.Z ω a j =
        ∑ l, coef a l * aux_sym_5538.Z.D j (aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b')) := by
      simp only [numberFieldMvpolyDef_13]
      rw [aux_sym_5538.Z.aeval_sum_eq_of_derivation_lem_5 hρ ω aux_sym_5538.eqns a b h_step_29888 (aux_sym_5538.Z.D j)]
      exact Finset.sum_congr rfl fun l _ => by rw [h_step_36023, h_step_26473]
    rw [aux_sym_4336]
    obtain ⟨h1, h2⟩ := sum_lem_4 φ Finset.univ _ fun l => φ.A.mul_mem (h_step_8070 a l).1 (hD j _)
    refine ⟨h1, h2.trans ?_⟩
    rw [Fintype.sum_option]
    simp only [β, Option.elim, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [φ.aux_lem_585 (h_step_8070 a l).1 (hD j _), h_step_12366]
    ring
  have hs' : aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs) / aux_sym_5538.Z.ξ b ^ e = aux_sym_5538.w (aux_sym_4987.aux_decl_265 b') := by
    rw [← aux_sym_5538.aeval_eq_lem_50 b']
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ h_step_29888)
  have h_step_27282 : aux_sym_5538.w (aux_sym_4987.aux_decl_265 b') ≠ 0 := fun h => h_step_51234 (by rw [h, φ.aux_sym_290])
  have hS : ∀ j, aux_sym_5538.Z.auxDef_5511 (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b j ∈ φ.A ∧
      φ.val (aux_sym_5538.Z.auxDef_5511 (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b j) = V none j := by
    intro j
    simp only [AuxNs455.auxDef_5511, AuxNs455.aux_sym_5438, hs', Pi.smul_apply, smul_eq_mul]
    refine ⟨φ.A.mul_mem (hinv b') (hD j _), (φ.aux_lem_585 (hinv b') (hD j _)).trans ?_⟩
    have hi := φ.aux_lem_585 (hinv b') (hw (aux_sym_4987.aux_decl_265 b')).1
    rw [inv_mul_cancel₀ h_step_27282, φ.aux_lem_319] at hi
    simp only [V, U, Option.elim]
    rw [eq_inv_of_mul_eq_one_left hi.symm, div_eq_inv_mul]
  have hbound : ∀ α : Fin aux_sym_5538.Z.n → Option (Fin (r + 1)) → F, (∀ i κ, v (α i κ) ≤ A) →
      v (Matrix.of fun i j => ∑ κ, α i κ * V κ j).det ≤
        (if IsNonarchimedean v then 1 else (G^[2] aux_sym_5538.m : ℝ)) *
          N ^ (G^[2] aux_sym_5538.m) * v (matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ (U ∘ L₀)) := by
    intro α hα
    have h := matrix_det_le_lem_9 v α V (zero_le_one.trans hA1) hα (v.nonneg _) hmax
    obtain ⟨hc1, aux_sym_514⟩ := aux_le_lem_6803 hG (g := g) hrm hgm hn
    have aux_sym_5406 : (N ^ g) ^ aux_sym_5538.Z.n ≤ N ^ (G^[2] aux_sym_5538.m) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hN1 aux_sym_514
    have aux_sym_7333 := v.nonneg (matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ (U ∘ L₀))
    simp only [A] at h
    split_ifs at h ⊢ with aux_sym_6589
    · refine (h.2 aux_sym_6589).trans ?_
      rw [one_mul, one_mul]
      exact mul_le_mul_of_nonneg_right aux_sym_5406 aux_sym_7333
    · refine h.1.trans ?_
      rw [Fintype.card_option, Fintype.card_fin, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ aux_sym_5406 (by positivity) (by positivity)) aux_sym_7333
      exact_mod_cast hc1
  refine ⟨U ∘ L₀, aux_sym_8036, ?_, ?_, ?_⟩
  · refine Real.iSup_le (fun f => ?_) (by positivity)
    obtain ⟨f, hf⟩ := f
    simp only [AuxNs455.finsetDef_178, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hf
    rcases hf with ⟨I, rfl⟩ | ⟨⟨J, i₀⟩, rfl⟩
    · change v (φ.val (Matrix.of fun i => numberFieldMvpolyDef_13 aux_sym_5538.Z ω (I i)).det) ≤ _
      rw [(det_eq_of_matrix_lem_29 φ (Matrix.of fun i => numberFieldMvpolyDef_13 aux_sym_5538.Z ω (I i)) fun i j => (hW _ _).1).2]
      have hM : (Matrix.of fun i j => φ.val ((Matrix.of fun i => numberFieldMvpolyDef_13 aux_sym_5538.Z ω (I i)) i j)) =
          Matrix.of fun i j => ∑ κ, β (I i) κ * V κ j := by
        ext i j
        exact (hW _ _).2
      rw [hM]
      exact hbound _ fun i κ => hβ _ _
    · let α : Fin aux_sym_5538.Z.n → Option (Fin (r + 1)) → F := fun i κ =>
        if i = i₀ then κ.elim 1 fun _ => 0 else β (J i) κ
      have hmem : ∀ i j, Matrix.updateRow (Matrix.of fun i => numberFieldMvpolyDef_13 aux_sym_5538.Z ω (J i)) i₀
          (aux_sym_5538.Z.auxDef_5511 (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b) i j ∈ φ.A := by
        intro i j
        rw [Matrix.updateRow_apply]
        split_ifs
        exacts [(hS j).1, (hW _ _).1]
      change v (φ.val (Matrix.updateRow (Matrix.of fun i => numberFieldMvpolyDef_13 aux_sym_5538.Z ω (J i)) i₀
        (aux_sym_5538.Z.auxDef_5511 (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b)).det) ≤ _
      rw [(det_eq_of_matrix_lem_29 φ _ hmem).2]
      have hM : (Matrix.of fun i j => φ.val (Matrix.updateRow
          (Matrix.of fun i => numberFieldMvpolyDef_13 aux_sym_5538.Z ω (J i)) i₀
          (aux_sym_5538.Z.auxDef_5511 (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b) i j)) =
          Matrix.of fun i j => ∑ κ, α i κ * V κ j := by
        ext i j
        simp only [Matrix.of_apply, Matrix.updateRow_apply, α]
        split_ifs
        · rw [(hS j).2, Fintype.sum_option]
          simp
        · exact (hW _ _).2
      rw [hM]
      refine hbound α fun i κ => ?_
      simp only [α]
      split_ifs
      · cases κ with
        | none => simpa using hA1
        | some l => simpa using zero_le_one.trans hA1
      · exact hβ _ _
  · intro t
    cases h : L₀ t with
    | none => exact Or.inr ⟨b', rfl, by simp [U, h]⟩
    | some l =>
      refine Or.inl ⟨l, b', rfl, ?_⟩
      simp only [Function.comp_apply, h, U, Option.elim]
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
  · intro aux_sym_6589 hθ t
    cases h : L₀ t with
    | none =>
      refine Or.inr ⟨b', by simp [U, h], ?_⟩
      simp only [Function.comp_apply, h, U, Option.elim]
      have hσ := hs.aeval_eq_of_mvpoly_lem_2 (z b / z o) fun l => z l / z b
      rw [show (fun i => z b / z o * (z i / z b)) = fun l => z l / z o from
        funext fun i => by field_simp] at hσ
      rw [(hw _).2]
      change v (aeval (fun l => z l / z o) (aux_sym_9076 θ qs) / (z b / z o) ^ e) ≤ 1
      rw [hσ, mul_div_cancel_left₀ _ (pow_ne_zero _ (div_ne_zero hzb h_step_49849)), aeval_of_mvpoly_lem_96]
      refine ((aeval_le_of_mvpoly_lem_17 v hq _ le_rfl fun o' => ?_).2 aux_sym_6589).trans (by simp)
      cases o' with
      | none => exact hθ
      | some l => exact h_step_508 l
    | some l =>
      left
      simp only [Function.comp_apply, h]
      exact (hU l).1.2.2 aux_sym_6589

end AuxNs6080

variable {r : ℕ} {B : Finset (Fin (r + 1))}

open Classical in
theorem alg_hom_finset_ne_zero_of_number_field_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_53332 : AuxNs32.AuxNs263 G) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k}
    {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : AuxNs2798 ρ) (h_step_15124 : AuxNs4373 g θ ρ ω)
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : aux_sym_388 g qs) {e : ℕ}
    (hs : (aux_sym_9076 θ qs).IsHomogeneous e) {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} (aux_sym_2965 : aeval z (aux_sym_9076 θ qs) ≠ 0) {o : Fin (r + 1)}
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀)
    (aux_sym_5538 : AuxNs6080 G θ ρ μ qs e z o B m₀) :
    ∃ 𝒢 : Finset aux_sym_5538.Z.K, Field.AuxNs1384 (G^[11] aux_sym_5538.m) (fun t : aux_sym_5538.T => aux_sym_5538.w t) 𝒢 ∧
      (∀ j i, aux_sym_5538.Z.D j (aux_sym_5538.w i) ∈ 𝒢) ∧
      ∀ φ : aux_sym_5167.V.AuxStruct13 aux_sym_5538.Z.K F, aux_sym_5538.Z.AuxNs5610 𝒢 z φ →
      (∀ i, aux_sym_5538.w i ∈ φ.A ∧ φ.val (aux_sym_5538.w i) = mvpolyAlgHomOptionDef θ qs e z o i) →
        ∀ (v : AbsoluteValue F ℝ) (b : Fin (r + 1)), (∀ b', v (z b') ≤ v (z b)) →
          ∃ I : Fin aux_sym_5538.Z.n → aux_sym_4987 r B, matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ I ≠ 0 ∧
            numberFieldMvpolyISupDef aux_sym_5538.Z ω (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e φ v b ≤
              (if IsNonarchimedean v then 1 else (G^[2] aux_sym_5538.m : ℝ)) *
                max 1 (v (algebraMap k F θ)) ^ (G^[2] aux_sym_5538.m) * v (matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ I) ∧
            (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = b ∧
                (I t = aux_sym_4987.aux_decl_310 l b' ∨ I t = aux_sym_4987.shift l b')) ∨
              ∃ b' : B, b'.1 = b ∧ I t = aux_sym_4987.aux_decl_265 b') ∧
            (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (aux_sym_5538.w (I t))) = 1 ∨
              ∃ b' : B, I t = aux_sym_4987.aux_decl_265 b' ∧ v (φ.val (aux_sym_5538.w (I t))) ≤ 1) := by
  classical
  have hgm : g ≤ aux_sym_5538.m := ((hG.aux_sym_117 g).le.trans hm₀).trans aux_sym_5538.aux_sym_4744
  have hrm : r + 1 ≤ aux_sym_5538.m := h_step_15124.aux_le_lem_9187.trans hgm
  have hD : ∀ j i, aux_sym_5538.Z.D j (aux_sym_5538.w i) ∈ (Finset.univ.image fun p : Fin aux_sym_5538.Z.n × aux_sym_4987 r B =>
      aux_sym_5538.Z.D p.1 (aux_sym_5538.w p.2)) ∪ Finset.univ.image fun b' : B => (aux_sym_5538.w (aux_sym_4987.aux_decl_265 b'))⁻¹ :=
    fun j i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))
  refine ⟨_, aux_sym_5538.finset_lem_81 hG h_step_53332 hrm, hD, fun φ h_step_31185 hw v b hvb => ?_⟩
  exact aux_sym_5538.alg_hom_aeval_ne_zero_lem_2 hG hρ ω h_step_15124.aux_eq_lem_12386 hq hs aux_sym_2965 hB hgm hrm aux_sym_5538.aux_sym_9024 φ (aux_sym_5538.aux_sym_1826 ▸ h_step_31185.1)
    (fun j i => h_step_31185.2.1 _ (hD j i))
    (fun b' => h_step_31185.2.1 _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b'))))
    hw v b hvb

end aux_sym_7037

end AuxNs3019.AuxNs4389
