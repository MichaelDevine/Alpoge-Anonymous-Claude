module
public import Proofs.PolynomialRings.GeneratedCotangentMvpolyPoly884
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CoreArithmetic.PolynomialRingsNs10CoreArithmeticEq
public import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisEq
public import Proofs.MatrixLinear.CoreArithmeticNs62PolynomialRingsEq
import Proofs.PolynomialRings.IsHomogeneousArtinGaloisEq
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveForm
open Arithmetic2.V.EffectiveForm MatrixLinearNs1410

private theorem matrix_linear_le_lem_1582 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g r n m : ℕ} (hr : r + 1 ≤ m)
    (hg : g ≤ m) (hn : n ≤ r) : ((r + 2) * 2 ^ (g + 1)) ^ n ≤ G^[2] m ∧ g * n ≤ G^[2] m := by
  have h1 : (r + 2) * 2 ^ (g + 1) ≤ G^[1] m := by
    calc (r + 2) * 2 ^ (g + 1) ≤ (m + 2) * (m + 2) ^ (m + 1) :=
          Nat.mul_le_mul (by omega)
            ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (m + 2) ^ (m + 2) := by ring
      _ ≤ G^[1] m := hG.2 m
  have h2 : n ≤ G^[1] m := (by omega : n ≤ m).trans (hG.core_arithmetic_le_lem_262 1 m)
  exact ⟨hG.artin_galois_le_of_nat_deg_lem h1 h2, hG.tensor_liouville_le_lem_8 (hg.trans (hG.core_arithmetic_le_lem_262 1 m)) h2⟩

section PolynomialRingsRelationsNs
variable {r : ℕ} {B : Finset (Fin (r + 1))} {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k]
  {θ : k} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ}

open Classical in
private theorem PolynomialRingsRelationsNs.matrix_linear_eq_lem_12570 (hG : CoreArithmeticNs3170 G) (h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G)
    (CoreArithmeticNs2082 : PolynomialRingsRelationsNs G θ ρ μ qs e z o B m₀) (hrm : r + 1 ≤ CoreArithmeticNs2082.m) :
    Field.FewOptimal (G^[11] CoreArithmeticNs2082.m) (fun t : CoreArithmeticNs2082.T => CoreArithmeticNs2082.w t)
      ((Finset.univ.image fun p : Fin CoreArithmeticNs2082.Z.n × PolynomialRingsNs1086 r B => CoreArithmeticNs2082.Z.D p.1 (CoreArithmeticNs2082.w p.2)) ∪
        Finset.univ.image fun b' : B => (CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b'))⁻¹) := by
  classical
  let E : ArtinGaloisNs758 := { K := CoreArithmeticNs2082.Z.K, τ := CoreArithmeticNs2082.T, y := fun t => CoreArithmeticNs2082.w t, indep := CoreArithmeticNs2082.indep }
  have log_height_finrank_log_le_lem_8 : ∀ i, AlgOfSize (G CoreArithmeticNs2082.m) E.y (CoreArithmeticNs2082.w i) := CoreArithmeticNs2082.size
  have hn := CoreArithmeticNs2082.inj_le_lem_42
  have h_step_hyp_47216 : ∀ c : ℤ, c.natAbs ≤ 1 → AlgOfSize (G^[2] CoreArithmeticNs2082.m) E.y (c : CoreArithmeticNs2082.Z.K) :=
    fun c hc => h_eq_hyp_9320.core_arithmetic_eq_lem_13166.combinatorics_graph_eq_lem_22 (log_height_finrank_log_le_lem_8 PolynomialRingsNs1086.matrixLinearDef_20) c (hc.trans Nat.one_le_two_pow)
  have hcard : Fintype.card E.τ ≤ G^[2] CoreArithmeticNs2082.m :=
    (CoreArithmeticNs2082.card_le_lem_374.trans (by omega)).trans (hG.core_arithmetic_le_lem_262 2 CoreArithmeticNs2082.m)
  have hD : ∀ j i, AlgOfSize (G^[3] CoreArithmeticNs2082.m) E.y (CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w i)) := by
    intro j i
    refine h_eq_hyp_9320.tendsto_exists_lem E (G^[2] CoreArithmeticNs2082.m) (CoreArithmeticNs2082.Z.D j) (CoreArithmeticNs2082.w i) ⟨hcard, hcard, fun t => ?_⟩
      ((log_height_finrank_log_le_lem_8 i).mono
        (show G^[1] CoreArithmeticNs2082.m ≤ G^[2] CoreArithmeticNs2082.m from hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
    have h := CoreArithmeticNs2082.dual j (CoreArithmeticNs2082.free.symm t)
    rw [Equiv.apply_symm_apply] at h
    change AlgOfSize _ _ (CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w t.1))
    rw [h]
    split_ifs
    · exact_mod_cast h_step_hyp_47216 1 (by simp)
    · exact_mod_cast h_step_hyp_47216 0 (by simp)
  have hinv : ∀ b' : B, AlgOfSize (G^[2] CoreArithmeticNs2082.m) E.y (CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b'))⁻¹ := fun b' =>
    h_eq_hyp_9320.core_arithmetic_eq_lem_13166.core_arithmetic_eq_lem_90 (log_height_finrank_log_le_lem_8 (PolynomialRingsNs1086.mvpolyPolyDef_38 b'))
  refine ⟨?_, fun x hx => ?_⟩
  · have hB : B.card ≤ r + 1 := (Finset.card_le_univ B).trans (by simp)
    calc _ ≤ _ := Finset.card_union_le _ _
      _ ≤ CoreArithmeticNs2082.Z.n * Fintype.card (PolynomialRingsNs1086 r B) + B.card := by
          gcongr
          · exact Finset.card_image_le.trans (by simp)
          · exact Finset.card_image_le.trans (by simp)
      _ ≤ CoreArithmeticNs2082.m * (1 + (CoreArithmeticNs2082.m + (CoreArithmeticNs2082.m * CoreArithmeticNs2082.m + (CoreArithmeticNs2082.m * CoreArithmeticNs2082.m + CoreArithmeticNs2082.m)))) + CoreArithmeticNs2082.m := by
          rw [card_eq_lem_72]
          gcongr <;> omega
      _ ≤ (CoreArithmeticNs2082.m + 1) ^ 4 := by nlinarith [Nat.zero_le CoreArithmeticNs2082.m]
      _ ≤ G^[3] CoreArithmeticNs2082.m := hG.artin_galois_le_of_nat_deg_lem (by have := hG.artin_galois_le_lem_3310 2 CoreArithmeticNs2082.m; omega)
          ((by norm_num : 4 ≤ 1000).trans (hG.core_arithmetic_le_lem_2840 CoreArithmeticNs2082.m))
      _ ≤ G^[11] CoreArithmeticNs2082.m := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨⟨j, i⟩, -, rfl⟩ := Finset.mem_image.mp hx
    exact (hD j i).mono (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
  · obtain ⟨b', -, rfl⟩ := Finset.mem_image.mp hx
    exact (hinv b').mono (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)

open Classical in
private theorem PolynomialRingsRelationsNs.matrix_linear_prop_lem_2258 (hG : CoreArithmeticNs3170 G) {g : ℕ} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : ArtinGaloisHelpersNs4 ρ)
    (h_eq_hyp_6320 : ∀ a b l, ∃ Q, Bounded2 g Q ∧ specialise θ Q = ω.c a b l) (hq : Bounded2 g qs)
    (hs : (specialise θ qs).IsHomogeneous e) (log_height_finrank_log_le_lem_8 : aeval z (specialise θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (CoreArithmeticNs2082 : PolynomialRingsRelationsNs G θ ρ μ qs e z o B m₀) (hgm : g ≤ CoreArithmeticNs2082.m)
    (hrm : r + 1 ≤ CoreArithmeticNs2082.m) (hn : CoreArithmeticNs2082.Z.n ≤ r) (φ : Arithmetic2.V.CoreArithmeticNs62 CoreArithmeticNs2082.Z.K F) (h_coeff_ne_hyp : z o ≠ 0)
    (hD : ∀ j i, CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w i) ∈ φ.A) (hinv : ∀ b' : B, (CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b'))⁻¹ ∈ φ.A)
    (hw : ∀ i, CoreArithmeticNs2082.w i ∈ φ.A ∧ φ.val (CoreArithmeticNs2082.w i) = mvpolyPolyDef_98 θ qs e z o i)
    (v : AbsoluteValue F ℝ) (b : Fin (r + 1)) (hvb : ∀ b', v (z b') ≤ v (z b)) :
    ∃ I : Fin CoreArithmeticNs2082.Z.n → PolynomialRingsNs1086 r B, wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ I ≠ 0 ∧
      mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e φ v b ≤
        (if IsNonarchimedean v then 1 else (G^[2] CoreArithmeticNs2082.m : ℝ)) *
          max 1 (v (algebraMap k F θ)) ^ (G^[2] CoreArithmeticNs2082.m) * v (wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ I) ∧
      (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = b ∧
          (I t = PolynomialRingsNs1086.coreArithmeticDef_68 l b' ∨ I t = PolynomialRingsNs1086.shift l b')) ∨
        ∃ b' : B, b'.1 = b ∧ I t = PolynomialRingsNs1086.mvpolyPolyDef_38 b') ∧
      (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (CoreArithmeticNs2082.w (I t))) = 1 ∨
        ∃ b' : B, I t = PolynomialRingsNs1086.mvpolyPolyDef_38 b' ∧ v (φ.val (CoreArithmeticNs2082.w (I t))) ≤ 1) := by
  have hzb : z b ≠ 0 := fun h =>
    h_coeff_ne_hyp (v.eq_zero.mp (le_antisymm (by simpa [h] using hvb o) (v.nonneg _)))
  set b' : B := ⟨b, (hB b).2 hzb⟩ with hb'
  have h_mem_hyp_2296 : CoreArithmeticNs2082.Z.ξ b ≠ 0 := CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_480 b'
  have h_step_hyp_22252 : ∀ l, φ.val (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b')) = z l / z b := fun l => by
    rw [(hw _).2]
    change (z l / z o) / (z b / z o) = z l / z b
    field_simp
  have h_le_hyp_120 : ∀ l, v (z l / z b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hvb l) (v.nonneg _)
  have h_step_hyp_57894 : φ.val (CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b')) ≠ 0 := by
    have hσ := hs.artin_galois_eq_of_mvpoly_poly_lem (z o)⁻¹ z
    rw [show (fun i => (z o)⁻¹ * z i) = fun l => z l / z o from funext fun i => by ring] at hσ
    rw [(hw _).2]
    change aeval (fun l => z l / z o) (specialise θ qs) / (z b / z o) ^ e ≠ 0
    rw [hσ]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_coeff_ne_hyp)) log_height_finrank_log_le_lem_8)
      (pow_ne_zero _ (div_ne_zero hzb h_coeff_ne_hyp))
  let U : Option (Fin (r + 1)) → PolynomialRingsNs1086 r B := fun κ => κ.elim (PolynomialRingsNs1086.mvpolyPolyDef_38 b') fun l =>
    if v (z l / z b) = 1 then PolynomialRingsNs1086.coreArithmeticDef_68 l b' else PolynomialRingsNs1086.shift l b'
  have hU : ∀ l, (φ.val (CoreArithmeticNs2082.w (U (some l))) ≠ 0 ∧ v (φ.val (CoreArithmeticNs2082.w (U (some l)))) ≤ 2 ∧
      (IsNonarchimedean v → v (φ.val (CoreArithmeticNs2082.w (U (some l)))) = 1)) ∧
      ∀ j, CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w (U (some l))) = CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b')) := by
    intro l
    by_cases h : v (z l / z b) = 1
    · simp only [U, Option.elim, h, ↓reduceIte, h_step_hyp_22252]
      exact ⟨⟨fun h0 => by simp [h0] at h, by linarith, fun _ => trivial⟩, fun _ => trivial⟩
    · simp only [U, Option.elim, h, ↓reduceIte, CoreArithmeticNs2082.polynomial_rings_eq_lem_6834, map_add,
        Derivation.map_one_eq_zero, zero_add]
      have h_coeff_eq_hyp_48 : φ.val (1 + CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b')) = 1 + z l / z b := by
        have := (mvpoly_poly_mem_lem_304 φ (fun _ : Unit => CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b')) (fun _ => (hw _).1)
          (1 + X ())).2
        simpa [h_step_hyp_22252] using this
      rw [h_coeff_eq_hyp_48]
      refine ⟨⟨fun h0 => h ?_, ?_, fun core_arithmetic_eq_lem_15176 => le_antisymm ?_ ?_⟩, fun _ => trivial⟩
      · rw [show z l / z b = -1 by linear_combination h0, map_neg_eq_map, map_one]
      · exact (v.add_le 1 _).trans (by rw [map_one]; linarith [h_le_hyp_120 l])
      · exact (core_arithmetic_eq_lem_15176 1 _).trans (max_le (map_one v).le (h_le_hyp_120 l))
      · have h1 := core_arithmetic_eq_lem_15176 (1 + z l / z b) (-(z l / z b))
        rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h1
        exact (le_max_iff.mp h1).resolve_right (not_le.mpr (lt_of_le_of_ne (h_le_hyp_120 l) h))
  let V : Option (Fin (r + 1)) → Fin CoreArithmeticNs2082.Z.n → F := fun κ j =>
    φ.val (CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w (U κ))) / φ.val (CoreArithmeticNs2082.w (U κ))
  have h_step_hyp_26212 : ∀ L : Fin CoreArithmeticNs2082.Z.n → Option (Fin (r + 1)),
      wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ (U ∘ L) = (Matrix.of fun i j => V (L i) j).det := fun L => by
    rw [wittSubspaceDef_178, ← Matrix.det_transpose]
    rfl
  have h_step_hyp_14018 : ∀ l j, φ.val (CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b'))) =
      φ.val (CoreArithmeticNs2082.w (U (some l))) * V (some l) j := fun l j => by
    simp only [V]
    rw [(hU l).2 j]
    field_simp [(hU l).1.1]
  have h_ne_zero_hyp_1726 : ∀ l, CoreArithmeticNs2082.Z.ξ l ∈ φ.A := fun l => CoreArithmeticNs2082.prop_fld_802 l ▸ (hw _).1
  have hex : ∃ L : Fin CoreArithmeticNs2082.Z.n → Option (Fin (r + 1)), wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ (U ∘ L) ≠ 0 := by
    have hlt : ∀ t : Fin CoreArithmeticNs2082.Z.n, ∃ l, PolynomialRingsNs1086.artinGaloisDef_50 l = ((CoreArithmeticNs2082.free t : CoreArithmeticNs2082.T) : PolynomialRingsNs1086 r B) :=
      fun t => by
        obtain ⟨l, -, hl⟩ := Finset.mem_image.mp (CoreArithmeticNs2082.val_fld_696 (CoreArithmeticNs2082.free t).2)
        exact ⟨l, hl⟩
    choose lt hlt using hlt
    have hK : ∀ l j, CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.Z.ξ l) = CoreArithmeticNs2082.Z.ξ b * CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b')) -
        CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b') * CoreArithmeticNs2082.Z.ξ b ^ 2 * CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 o b')) := by
      intro l j
      have h1 := congrArg (CoreArithmeticNs2082.Z.D j) (CoreArithmeticNs2082.polynomial_rings_eq_lem_1494 l b')
      have h2 := congrArg (CoreArithmeticNs2082.Z.D j) (CoreArithmeticNs2082.polynomial_rings_eq_lem_1494 o b')
      have h3 := CoreArithmeticNs2082.polynomial_rings_eq_lem_1494 o b'
      rw [CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_508] at h2 h3
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1 h2
      rw [Derivation.map_one_eq_zero] at h2
      linear_combination (-1 : CoreArithmeticNs2082.Z.K) * h1 + (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b') * CoreArithmeticNs2082.Z.ξ b) * h2 -
        (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b') * CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.Z.ξ b)) * h3
    let γ : Fin CoreArithmeticNs2082.Z.n → Option (Fin (r + 1)) → F := fun t κ => κ.elim 0 fun l =>
      φ.val (CoreArithmeticNs2082.w (U (some l))) * ((if l = lt t then φ.val (CoreArithmeticNs2082.Z.ξ b) else 0) -
        if l = o then φ.val (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 (lt t) b')) * φ.val (CoreArithmeticNs2082.Z.ξ b) ^ 2 else 0)
    have artin_galois_le_lem_3434 : (Matrix.of fun t j => ∑ κ, γ t κ * V κ j) = 1 := by
      ext t j
      rw [Matrix.one_apply, Matrix.of_apply, Fintype.sum_option]
      have zmodDef_48 := mvpoly_poly_mem_lem_304 φ ![CoreArithmeticNs2082.Z.ξ b, CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 (lt t) b')),
        CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 (lt t) b'), CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 o b'))]
        (fun i => by fin_cases i <;> simp [h_ne_zero_hyp_1726, hD, (hw _).1]) (X 0 * X 1 - X 2 * X 0 ^ 2 * X 3)
      simp only [map_sub, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at zmodDef_48
      have h_supp_mem_hyp_54 : CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.Z.ξ (lt t)) = if j = t then 1 else 0 := by
        rw [← CoreArithmeticNs2082.prop_fld_802, hlt t]
        exact CoreArithmeticNs2082.dual j t
      rw [← hK, h_supp_mem_hyp_54] at zmodDef_48
      have hsum : ∑ l, γ t (some l) * V (some l) j = φ.val (CoreArithmeticNs2082.Z.ξ b) *
          φ.val (CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 (lt t) b'))) -
          φ.val (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 (lt t) b')) * φ.val (CoreArithmeticNs2082.Z.ξ b) ^ 2 *
            φ.val (CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 o b'))) := by
        have hl : ∀ l, γ t (some l) * V (some l) j =
            ((if l = lt t then φ.val (CoreArithmeticNs2082.Z.ξ b) else 0) -
              if l = o then φ.val (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 (lt t) b')) * φ.val (CoreArithmeticNs2082.Z.ξ b) ^ 2
              else 0) * φ.val (CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b'))) := fun l => by
          simp only [γ, Option.elim]
          rw [h_step_hyp_14018]
          ring
        simp only [hl, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [hsum, ← zmodDef_48.2]
      simp only [γ, Option.elim, zero_mul, zero_add]
      by_cases h : t = j
      · simp [h, φ.tensor_liouville_eq_zero_lem_2]
      · simp [h, Ne.symm h, φ.artin_galois_eq_zero_lem_6]
    have diff_det_eq_of_matrix_lem_6 := congrArg Matrix.det artin_galois_le_lem_3434
    rw [matrix_det_prod_eq_lem_64, Matrix.det_one] at diff_det_eq_of_matrix_lem_6
    obtain ⟨L, -, hL⟩ := Finset.exists_ne_zero_of_sum_ne_zero (diff_det_eq_of_matrix_lem_6 ▸ one_ne_zero)
    exact ⟨L, (h_step_hyp_26212 L).symm ▸ right_ne_zero_of_mul hL⟩
  obtain ⟨L₀, h_lt_hyp_1648⟩ := Finite.exists_max fun L : Fin CoreArithmeticNs2082.Z.n → Option (Fin (r + 1)) =>
    v (wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ (U ∘ L))
  have hmax : ∀ L : Fin CoreArithmeticNs2082.Z.n → Option (Fin (r + 1)),
      v (Matrix.of fun i j => V (L i) j).det ≤ v (wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ (U ∘ L₀)) :=
    fun L => h_step_hyp_26212 L ▸ h_lt_hyp_1648 L
  have coeff_ne_zero_of_val_lem : wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ (U ∘ L₀) ≠ 0 := fun h0 => by
    obtain ⟨L, hL⟩ := hex
    have := h_lt_hyp_1648 L
    rw [h0, map_zero] at this
    exact hL (v.eq_zero.mp (le_antisymm this (v.nonneg _)))
  choose IsAbsExistsPred382 h_step_hyp_41678 matrix_linear_eq_lem_12664 using h_eq_hyp_6320
  set N := max 1 (v (algebraMap k F θ)) with hN
  have hN1 : 1 ≤ N := le_max_left _ _
  let h_step_hyp_44954 : Option (Fin (r + 1)) → PolynomialRingsNs1086 r B := fun o' =>
    o'.elim PolynomialRingsNs1086.matrixLinearDef_20 fun l => PolynomialRingsNs1086.coreArithmeticDef_68 l b'
  let coef : Fin ω.g → Fin (r + 1) → CoreArithmeticNs2082.Z.K := fun a l =>
    aeval (fun o' => CoreArithmeticNs2082.w (h_step_hyp_44954 o')) (IsAbsExistsPred382 a b l)
  have h_step_hyp_29984 : ∀ l, CoreArithmeticNs2082.Z.ξ l / CoreArithmeticNs2082.Z.ξ b = CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b') := fun l =>
    (eq_div_of_mul_eq h_mem_hyp_2296 (CoreArithmeticNs2082.polynomial_rings_eq_lem_1494 l b')).symm
  have h_step_hyp_40776 : ∀ a l, aeval (fun l' => CoreArithmeticNs2082.Z.ξ l' / CoreArithmeticNs2082.Z.ξ b) (ω.c a b l) = coef a l :=
    fun a l => by
      rw [← matrix_linear_eq_lem_12664, polynomial_rings_eq_of_mvpoly_poly_lem_1264]
      congr 2
      funext o'
      cases o' with
      | none => exact CoreArithmeticNs2082.val_fld_3228.symm
      | some l' => exact h_step_hyp_29984 l'
  have h_exp_le_hyp_16 : ∀ a l, coef a l ∈ φ.A ∧ v (φ.val (coef a l)) ≤ 2 ^ g * N ^ g ∧
      (IsNonarchimedean v → v (φ.val (coef a l)) ≤ N ^ g) := fun a l => by
    obtain ⟨hm, core_arithmetic_eq_lem_15176⟩ := mvpoly_poly_mem_lem_304 φ (fun o' => CoreArithmeticNs2082.w (h_step_hyp_44954 o')) (fun o' => (hw _).1) (IsAbsExistsPred382 a b l)
    refine ⟨hm, ?_⟩
    rw [core_arithmetic_eq_lem_15176]
    refine polynomial_rings_le_of_mvpoly_poly_lem_180 v (h_step_hyp_41678 a b l) _ hN1 fun o' => ?_
    cases o' with
    | none => exact (congrArg v ((hw _).2)).le.trans (le_max_right _ _)
    | some l' => exact (congrArg v (h_step_hyp_22252 l')).le.trans ((h_le_hyp_120 l').trans hN1)
  let β : Fin ω.g → Option (Fin (r + 1)) → F := fun a κ => κ.elim 0 fun l =>
    φ.val (coef a l) * φ.val (CoreArithmeticNs2082.w (U (some l)))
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
      have hc := h_exp_le_hyp_16 a l
      have hu := (hU l).1
      split_ifs with core_arithmetic_eq_lem_15176
      · rw [hu.2.2 core_arithmetic_eq_lem_15176, mul_one, one_mul]
        exact hc.2.2 core_arithmetic_eq_lem_15176
      · calc v (φ.val (coef a l)) * v (φ.val (CoreArithmeticNs2082.w (U (some l)))) ≤ (2 ^ g * N ^ g) * 2 :=
            mul_le_mul hc.2.1 hu.2.1 (v.nonneg _) (by positivity)
          _ = 2 ^ (g + 1) * N ^ g := by ring
  have hW : ∀ a j, mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω a j ∈ φ.A ∧
      φ.val (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω a j) = ∑ κ, β a κ * V κ j := by
    intro a j
    have sumDef_264 : mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω a j =
        ∑ l, coef a l * CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b')) := by
      simp only [mvpolyPolyDef_884]
      rw [CoreArithmeticNs2082.Z.sum_eq_of_mvpoly_poly_lem_56 hρ ω CoreArithmeticNs2082.eqns a b h_mem_hyp_2296 (CoreArithmeticNs2082.Z.D j)]
      exact Finset.sum_congr rfl fun l _ => by rw [h_step_hyp_40776, h_step_hyp_29984]
    rw [sumDef_264]
    obtain ⟨h1, h2⟩ := sum_mem_lem_4 φ Finset.univ _ fun l => φ.A.mul_mem (h_exp_le_hyp_16 a l).1 (hD j _)
    refine ⟨h1, h2.trans ?_⟩
    rw [Fintype.sum_option]
    simp only [β, Option.elim, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [φ.artin_galois_mem_lem_24 (h_exp_le_hyp_16 a l).1 (hD j _), h_step_hyp_14018]
    ring
  have hs' : aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs) / CoreArithmeticNs2082.Z.ξ b ^ e = CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b') := by
    rw [← CoreArithmeticNs2082.polynomial_rings_eq_lem_2260 b']
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ h_mem_hyp_2296)
  have h_dvd_hyp_124 : CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b') ≠ 0 := fun h => h_step_hyp_57894 (by rw [h, φ.artin_galois_eq_zero_lem_6])
  have hS : ∀ j, CoreArithmeticNs2082.Z.coreArithmeticDef_1144 (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b j ∈ φ.A ∧
      φ.val (CoreArithmeticNs2082.Z.coreArithmeticDef_1144 (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b j) = V none j := by
    intro j
    simp only [PolynomialRingsNs116.coreArithmeticDef_1144, PolynomialRingsNs116.deriv_sum_eq_lem_42, hs', Pi.smul_apply, smul_eq_mul]
    refine ⟨φ.A.mul_mem (hinv b') (hD j _), (φ.artin_galois_mem_lem_24 (hinv b') (hD j _)).trans ?_⟩
    have hi := φ.artin_galois_mem_lem_24 (hinv b') (hw (PolynomialRingsNs1086.mvpolyPolyDef_38 b')).1
    rw [inv_mul_cancel₀ h_dvd_hyp_124, φ.tensor_liouville_eq_zero_lem_2] at hi
    simp only [V, U, Option.elim]
    rw [eq_inv_of_mul_eq_one_left hi.symm, div_eq_inv_mul]
  have hbound : ∀ α : Fin CoreArithmeticNs2082.Z.n → Option (Fin (r + 1)) → F, (∀ i κ, v (α i κ) ≤ A) →
      v (Matrix.of fun i j => ∑ κ, α i κ * V κ j).det ≤
        (if IsNonarchimedean v then 1 else (G^[2] CoreArithmeticNs2082.m : ℝ)) *
          N ^ (G^[2] CoreArithmeticNs2082.m) * v (wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ (U ∘ L₀)) := by
    intro α hα
    have h := matrix_det_card_le_lem_4 v α V (zero_le_one.trans hA1) hα (v.nonneg _) hmax
    obtain ⟨hc1, norm_le_lem_26⟩ := matrix_linear_le_lem_1582 hG (g := g) hrm hgm hn
    have deriv_coeff_nat_deg_le_lem_6 : (N ^ g) ^ CoreArithmeticNs2082.Z.n ≤ N ^ (G^[2] CoreArithmeticNs2082.m) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hN1 norm_le_lem_26
    have prop_fld_1538 := v.nonneg (wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ (U ∘ L₀))
    simp only [A] at h
    split_ifs at h ⊢ with core_arithmetic_eq_lem_15176
    · refine (h.2 core_arithmetic_eq_lem_15176).trans ?_
      rw [one_mul, one_mul]
      exact mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 prop_fld_1538
    · refine h.1.trans ?_
      rw [Fintype.card_option, Fintype.card_fin, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ deriv_coeff_nat_deg_le_lem_6 (by positivity) (by positivity)) prop_fld_1538
      exact_mod_cast hc1
  refine ⟨U ∘ L₀, coeff_ne_zero_of_val_lem, ?_, ?_, ?_⟩
  · refine Real.iSup_le (fun f => ?_) (by positivity)
    obtain ⟨f, hf⟩ := f
    simp only [PolynomialRingsNs116.coreArithmeticDef_1128, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hf
    rcases hf with ⟨I, rfl⟩ | ⟨⟨J, i₀⟩, rfl⟩
    · change v (φ.val (Matrix.of fun i => mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω (I i)).det) ≤ _
      rw [(det_mem_of_matrix_lem_30 φ (Matrix.of fun i => mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω (I i)) fun i j => (hW _ _).1).2]
      have hM : (Matrix.of fun i j => φ.val ((Matrix.of fun i => mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω (I i)) i j)) =
          Matrix.of fun i j => ∑ κ, β (I i) κ * V κ j := by
        ext i j
        exact (hW _ _).2
      rw [hM]
      exact hbound _ fun i κ => hβ _ _
    · let α : Fin CoreArithmeticNs2082.Z.n → Option (Fin (r + 1)) → F := fun i κ =>
        if i = i₀ then κ.elim 1 fun _ => 0 else β (J i) κ
      have hmem : ∀ i j, Matrix.updateRow (Matrix.of fun i => mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω (J i)) i₀
          (CoreArithmeticNs2082.Z.coreArithmeticDef_1144 (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b) i j ∈ φ.A := by
        intro i j
        rw [Matrix.updateRow_apply]
        split_ifs
        exacts [(hS j).1, (hW _ _).1]
      change v (φ.val (Matrix.updateRow (Matrix.of fun i => mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω (J i)) i₀
        (CoreArithmeticNs2082.Z.coreArithmeticDef_1144 (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b)).det) ≤ _
      rw [(det_mem_of_matrix_lem_30 φ _ hmem).2]
      have hM : (Matrix.of fun i j => φ.val (Matrix.updateRow
          (Matrix.of fun i => mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω (J i)) i₀
          (CoreArithmeticNs2082.Z.coreArithmeticDef_1144 (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b) i j)) =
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
  · intro core_arithmetic_eq_lem_15176 hθ t
    cases h : L₀ t with
    | none =>
      refine Or.inr ⟨b', by simp [U, h], ?_⟩
      simp only [Function.comp_apply, h, U, Option.elim]
      have hσ := hs.artin_galois_eq_of_mvpoly_poly_lem (z b / z o) fun l => z l / z b
      rw [show (fun i => z b / z o * (z i / z b)) = fun l => z l / z o from
        funext fun i => by field_simp] at hσ
      rw [(hw _).2]
      change v (aeval (fun l => z l / z o) (specialise θ qs) / (z b / z o) ^ e) ≤ 1
      rw [hσ, mul_div_cancel_left₀ _ (pow_ne_zero _ (div_ne_zero hzb h_coeff_ne_hyp)), polynomial_rings_eq_of_mvpoly_poly_lem_1264]
      refine ((polynomial_rings_le_of_mvpoly_poly_lem_180 v hq _ le_rfl fun o' => ?_).2 core_arithmetic_eq_lem_15176).trans (by simp)
      cases o' with
      | none => exact hθ
      | some l => exact h_le_hyp_120 l
    | some l =>
      left
      simp only [Function.comp_apply, h]
      exact (hU l).1.2.2 core_arithmetic_eq_lem_15176

end PolynomialRingsRelationsNs

variable {r : ℕ} {B : Finset (Fin (r + 1))}

open Classical in
theorem matrix_linear_prop_of_mvpoly_poly_lem_232 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k}
    {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : ArtinGaloisHelpersNs4 ρ) (h_step_hyp_17138 : PolynomialRingsNs1504 g θ ρ ω)
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : Bounded2 g qs) {e : ℕ}
    (hs : (specialise θ qs).IsHomogeneous e) {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} (log_height_finrank_log_le_lem_8 : aeval z (specialise θ qs) ≠ 0) {o : Fin (r + 1)}
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀)
    (CoreArithmeticNs2082 : PolynomialRingsRelationsNs G θ ρ μ qs e z o B m₀) :
    ∃ 𝒢 : Finset CoreArithmeticNs2082.Z.K, Field.FewOptimal (G^[11] CoreArithmeticNs2082.m) (fun t : CoreArithmeticNs2082.T => CoreArithmeticNs2082.w t) 𝒢 ∧
      (∀ j i, CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w i) ∈ 𝒢) ∧
      ∀ φ : Arithmetic2.V.CoreArithmeticNs62 CoreArithmeticNs2082.Z.K F, CoreArithmeticNs2082.Z.ArtinGaloisNs2558 𝒢 z φ →
      (∀ i, CoreArithmeticNs2082.w i ∈ φ.A ∧ φ.val (CoreArithmeticNs2082.w i) = mvpolyPolyDef_98 θ qs e z o i) →
        ∀ (v : AbsoluteValue F ℝ) (b : Fin (r + 1)), (∀ b', v (z b') ≤ v (z b)) →
          ∃ I : Fin CoreArithmeticNs2082.Z.n → PolynomialRingsNs1086 r B, wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ I ≠ 0 ∧
            mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e φ v b ≤
              (if IsNonarchimedean v then 1 else (G^[2] CoreArithmeticNs2082.m : ℝ)) *
                max 1 (v (algebraMap k F θ)) ^ (G^[2] CoreArithmeticNs2082.m) * v (wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ I) ∧
            (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = b ∧
                (I t = PolynomialRingsNs1086.coreArithmeticDef_68 l b' ∨ I t = PolynomialRingsNs1086.shift l b')) ∨
              ∃ b' : B, b'.1 = b ∧ I t = PolynomialRingsNs1086.mvpolyPolyDef_38 b') ∧
            (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (CoreArithmeticNs2082.w (I t))) = 1 ∨
              ∃ b' : B, I t = PolynomialRingsNs1086.mvpolyPolyDef_38 b' ∧ v (φ.val (CoreArithmeticNs2082.w (I t))) ≤ 1) := by
  classical
  have hgm : g ≤ CoreArithmeticNs2082.m := ((hG.core_arithmetic_le_lem_36 g).le.trans hm₀).trans CoreArithmeticNs2082.artin_galois_le_lem_1488
  have hrm : r + 1 ≤ CoreArithmeticNs2082.m := h_step_hyp_17138.artin_galois_le_lem_3206.trans hgm
  have hD : ∀ j i, CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w i) ∈ (Finset.univ.image fun p : Fin CoreArithmeticNs2082.Z.n × PolynomialRingsNs1086 r B =>
      CoreArithmeticNs2082.Z.D p.1 (CoreArithmeticNs2082.w p.2)) ∪ Finset.univ.image fun b' : B => (CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b'))⁻¹ :=
    fun j i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))
  refine ⟨_, CoreArithmeticNs2082.matrix_linear_eq_lem_12570 hG h_eq_hyp_9320 hrm, hD, fun φ h_le_hyp_8720 hw v b hvb => ?_⟩
  exact CoreArithmeticNs2082.matrix_linear_prop_lem_2258 hG hρ ω h_step_hyp_17138.artin_galois_exists_lem_762 hq hs log_height_finrank_log_le_lem_8 hB hgm hrm CoreArithmeticNs2082.inj_le_lem_42 φ (CoreArithmeticNs2082.core_arithmetic_eq_lem_3826 ▸ h_le_hyp_8720.1)
    (fun j i => h_le_hyp_8720.2.1 _ (hD j i))
    (fun b' => h_le_hyp_8720.2.1 _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b'))))
    hw v b hvb

end EffectiveForm

end Corollaries.GeneratedCotangent
