import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly38
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealIff
import Proofs.General.AuxLemmas35
import Proofs.Matrix.MatrixDetSubmodule5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.Z.IntermediateFieldDerivationNs19

open aux_sym_1422 (complexDef_349 complexDef_637)

noncomputable section


theorem aux_lem_2589 (h2f : eventuallyDef_14) {β : Type} [Finite β] [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d, ∀ᶠ m in hyp, Q m d := by
  classical
  obtain ⟨b, hb⟩ := h2f β (fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β)
  refine ⟨b, (h.and hb).mono fun m hm => ?_⟩
  obtain ⟨hm1, aux_sym_3668⟩ := hm
  rw [dif_pos hm1] at aux_sym_3668
  exact aux_sym_3668 ▸ hm1.choose_spec

theorem eventually_exists_lem_2 {β : Type} [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d : ℕ → β, ∀ᶠ m in hyp, Q m (d m) := by
  classical
  refine ⟨fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β,
    h.mono fun m hm => ?_⟩
  simp only [dif_pos hm]
  exact hm.choose_spec

abbrev aux_sym_67 : Type := FractionRing aux_sym_10665

open Classical in
def toM (f : auxDef_1609 → ℂ) : aux_sym_67 := if h : f ∈ aux_sym_10665 then algebraMap aux_sym_10665 aux_sym_67 ⟨f, h⟩ else 0

theorem alg_hom_eq_of_complex_lem {f : auxDef_1609 → ℂ} (h : f ∈ aux_sym_10665) : toM f = algebraMap aux_sym_10665 aux_sym_67 ⟨f, h⟩ := by
  rw [toM, dif_pos h]

theorem iff_of_complex_lem_35 {f g : auxDef_1609 → ℂ} (hf : f ∈ aux_sym_10665) (hg : g ∈ aux_sym_10665) : toM f = toM g ↔ f = g := by
  rw [alg_hom_eq_of_complex_lem hf, alg_hom_eq_of_complex_lem hg]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective aux_sym_10665 aux_sym_67 h)
  · intro h
    subst h
    rfl

theorem iff_of_complex_lem_112 {f : auxDef_1609 → ℂ} (hf : f ∈ aux_sym_10665) : toM f = 0 ↔ f = 0 := by
  rw [alg_hom_eq_of_complex_lem hf]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective aux_sym_10665 aux_sym_67 (h.trans (map_zero _).symm))
  · intro h
    subst h
    exact map_zero (algebraMap aux_sym_10665 aux_sym_67)

theorem aux_sym_5914 (c : ℂ) : (fun _ : auxDef_1609 => c) ∈ aux_sym_10665 := aux_sym_10665.algebraMap_mem c

theorem alg_hom_complex_eq_lem_4 (c : ℂ) : toM (fun _ => c) = algebraMap ℂ aux_sym_67 c := by
  rw [alg_hom_eq_of_complex_lem (aux_sym_5914 c), IsScalarTower.algebraMap_apply ℂ aux_sym_10665 aux_sym_67]
  rfl

theorem eq_of_complex_lem_199 {f g : auxDef_1609 → ℂ} (hf : f ∈ aux_sym_10665) (hg : g ∈ aux_sym_10665) : toM (f * g) = toM f * toM g := by
  rw [alg_hom_eq_of_complex_lem hf, alg_hom_eq_of_complex_lem hg, alg_hom_eq_of_complex_lem (aux_sym_10665.mul_mem hf hg), ← map_mul]
  rfl

theorem eq_of_complex_lem_242 {f g : auxDef_1609 → ℂ} (hf : f ∈ aux_sym_10665) (hg : g ∈ aux_sym_10665) : toM (f + g) = toM f + toM g := by
  rw [alg_hom_eq_of_complex_lem hf, alg_hom_eq_of_complex_lem hg, alg_hom_eq_of_complex_lem (aux_sym_10665.add_mem hf hg), ← map_add]
  rfl

theorem eq_of_complex_lem_822 {f g : auxDef_1609 → ℂ} (hf : f ∈ aux_sym_10665) (hg : g ∈ aux_sym_10665) : toM (f - g) = toM f - toM g := by
  rw [alg_hom_eq_of_complex_lem hf, alg_hom_eq_of_complex_lem hg, alg_hom_eq_of_complex_lem (aux_sym_10665.sub_mem hf hg), ← map_sub]
  rfl

theorem eq_of_complex_lem_689 {f : auxDef_1609 → ℂ} (hf : f ∈ aux_sym_10665) (k : ℕ) : toM (f ^ k) = toM f ^ k := by
  rw [alg_hom_eq_of_complex_lem hf, alg_hom_eq_of_complex_lem (aux_sym_10665.pow_mem hf k), ← map_pow]
  rfl

theorem mvpoly_alg_hom_mem_lem {σ : Type} (P : MvPolynomial σ ℂ) (f : σ → auxDef_1609 → ℂ) (hf : ∀ j, f j ∈ aux_sym_10665) :
    (fun s => MvPolynomial.eval (fun j => f j s) P) ∈ aux_sym_10665 ∧
      MvPolynomial.eval₂ (algebraMap ℂ aux_sym_67) (fun j => toM (f j)) P =
        toM (fun s => MvPolynomial.eval (fun j => f j s) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.eval₂_C]
    exact ⟨aux_sym_5914 a, (alg_hom_complex_eq_lem_4 a).symm⟩
  | add p q hp hq =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p + q)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) +
          (fun s => MvPolynomial.eval (fun j => f j s) q) := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_add, hp.2, hq.2, eq_of_complex_lem_242 hp.1 hq.1]
    exact ⟨aux_sym_10665.add_mem hp.1 hq.1, rfl⟩
  | mul_X p j hp =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p * MvPolynomial.X j)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) * f j := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp.2, eq_of_complex_lem_199 hp.1 (hf j)]
    exact ⟨aux_sym_10665.mul_mem hp.1 (hf j), rfl⟩

theorem mvpoly_eval_lem_11 {β : Type} [CommRing β] {σ : Type} (P : MvPolynomial σ ℂ) (f : ℂ →+* β)
    (g : ℂ →+* aux_sym_2662.Z.aux_sym_348 β) (hg : ∀ a, g a = ((fun _ => f a : ℕ → β) : aux_sym_2662.Z.aux_sym_348 β)) (u : ℕ → σ → β) :
    MvPolynomial.eval₂ g (fun j => ((fun m => u m j : ℕ → β) : aux_sym_2662.Z.aux_sym_348 β)) P =
      ((fun m => MvPolynomial.eval₂ f (u m) P : ℕ → β) : aux_sym_2662.Z.aux_sym_348 β) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact hg a
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, hp, hq]
    rfl
  | mul_X p j hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp]
    rfl

theorem eventually_iff_lem_4 {β : Type} [Zero β] (u : ℕ → β) :
    ((u : ℕ → β) : aux_sym_2662.Z.aux_sym_348 β) = 0 ↔ ∀ᶠ m in hyp, u m = 0 := by
  rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
  rfl

def aux_sym_9385 {aux_sym_5270 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ aux_sym_5270) {n : ℕ} (i k : Fin n)
    (Ψ : Polynomial (Polynomial aux_sym_1422.aux_sym_4014)) : MvPolynomial (Fin n) aux_sym_5270 :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom
    (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
    (MvPolynomial.X k) Ψ

theorem mvpoly_poly_of_intermediate_field_lem {aux_sym_5270 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ aux_sym_5270) {n : ℕ}
    (i k : Fin n) (Ψ : Polynomial (Polynomial aux_sym_1422.aux_sym_4014)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (aux_sym_9385 hQb i k Ψ) =
      Polynomial.evalEval (v i) (v k) (aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_1422.aux_sym_4014 Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
        (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
        (MvPolynomial.X k))) =
      (Polynomial.evalEvalRingHom (v i) (v k)).comp (aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_1422.aux_sym_4014) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
            (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
            (MvPolynomial.X k))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v i) (v k)).comp (aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_1422.aux_sym_4014)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [aux_sym_1422.C.polyRingHomAlgHomDef_4]
        · simp [aux_sym_1422.C.polyRingHomAlgHomDef_4]
      exact RingHom.congr_fun h2 q
    · simp [aux_sym_1422.C.polyRingHomAlgHomDef_4]
  have := RingHom.congr_fun key Ψ
  simpa [aux_sym_9385, Polynomial.coe_evalEvalRingHom] using this

theorem of_intermediate_field_mvpoly_lem_7 (aux_sym_2909 : aux_sym_1422.C.aux_sym_6164) {aux_sym_5270 : IntermediateField ℚ ℂ}
    (hQb : algebraicClosure ℚ ℂ ≤ aux_sym_5270) {n : ℕ} {ι : Type} [Nonempty ι] (p : ι → Fin n → ℂ)
    (q : Fin n → ℂ)
    (h : ∀ F : MvPolynomial (Fin n) aux_sym_5270, (∀ s, MvPolynomial.aeval (p s) F = 0) →
      MvPolynomial.aeval q F = 0)
    (N : ℕ) (i k : Fin n) (hN : ∀ s, complexDef_349 N (p s i) (p s k)) : complexDef_349 N (q i) (q k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (hN (Classical.arbitrary ι)) (aux_sym_1422.of_complex_lem_649 _ _)
    · exact h0
  obtain ⟨r, Ψ, hΨ⟩ := aux_sym_2909 N hN1
  rw [hΨ]
  intro j
  have := h (aux_sym_9385 hQb i k (Ψ j)) (fun s => by rw [mvpoly_poly_of_intermediate_field_lem]; exact (hΨ _ _).1 (hN s) j)
  rwa [mvpoly_poly_of_intermediate_field_lem] at this

theorem eq_of_complex_lem_566 {z : ℂ} (h : 0 < z.im) : aux_sym_2662.aux_sym_5590 z = aux_sym_1422.aux_sym_5590 z := by
  rw [aux_sym_2662.aux_sym_5590, dif_pos h, ← aux_sym_1422.complex_eq_lem_22 ⟨z, h⟩]

theorem aux_lem_20386 : ¬ (Set.univ : Set auxDef_1609).Countable := by
  rw [Set.countable_univ_iff]
  intro hc
  have h1 := Cardinal.mk_le_aleph0_iff.2 hc
  rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)

theorem matrix_det_lt_lem_2 (h_step_13057 : aux_sym_9337) (aux_sym_5952 : aux_sym_1422.J.matrixDetComplexDef_32) {f g : auxDef_1609 → ℂ} (hf : f ∈ aux_sym_10665) (hg : g ∈ aux_sym_10665)
    (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im) (N : ℕ)
    (hN : ∀ s, complexDef_349 N (aux_sym_2662.aux_sym_5590 (f s)) (aux_sym_2662.aux_sym_5590 (g s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, 0 < M.det ∧
      ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ)) := by
  classical
  have hex : ∀ s, ∃ M : Matrix (Fin 2) (Fin 2) ℤ, aux_sym_1422.matrixDetComplexDef_46 M (f s) (g s) := fun s => by
    obtain ⟨M, -, -, hM⟩ := aux_sym_5952 N (f s) (g s) (hfi s) (hgi s)
      (by rw [← eq_of_complex_lem_566 (hfi s), ← eq_of_complex_lem_566 (hgi s)]; exact hN s)
    exact ⟨M, hM⟩
  choose Mf hMf using hex
  have h_step_23817 : ∃ M, ¬ {s | Mf s = M}.Countable := by
    by_contra hcon
    push Not at hcon
    apply aux_lem_20386
    have e : (Set.univ : Set auxDef_1609) = ⋃ M, {s | Mf s = M} := by
      ext s
      simp
    rw [e]
    have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
      inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
    exact Set.countable_iUnion hcon
  obtain ⟨M, hM⟩ := h_step_23817
  obtain ⟨s0, hs0⟩ : {s | Mf s = M}.Nonempty :=
    Set.nonempty_iff_ne_empty.2 (fun he => hM (he ▸ Set.countable_empty))
  refine ⟨M, ?_, ?_⟩
  · have h0 := (hMf s0).1
    rwa [show Mf s0 = M from hs0] at h0
  · let h : auxDef_1609 → ℂ := fun s =>
      (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) - g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))
    have hmem : h ∈ aux_sym_10665 :=
      aux_sym_10665.sub_mem (aux_sym_10665.add_mem (aux_sym_10665.mul_mem (aux_sym_5914 _) hf) (aux_sym_5914 _))
        (aux_sym_10665.mul_mem hg (aux_sym_10665.add_mem (aux_sym_10665.mul_mem (aux_sym_5914 _) hf) (aux_sym_5914 _)))
    have hz : h = 0 := by
      by_contra aux_sym_8036
      refine hM (Set.Countable.mono (fun s hs => ?_) (h_step_13057 h hmem aux_sym_8036))
      have hs' : Mf s = M := hs
      have h1 := (hMf s).2
      rw [hs'] at h1
      show h s = 0
      simp only [h]
      rw [h1]
      ring
    intro s
    have h2 := congrFun hz s
    simp only [h, Pi.zero_apply] at h2
    exact sub_eq_zero.1 h2

theorem mem_of_complex_lem_87 (h4 : aux_sym_9861) {f : auxDef_1609 → ℂ} (hf : f ∈ aux_sym_10665) (hfi : ∀ s, 0 < (f s).im) :
    (fun s => aux_sym_2662.aux_sym_5590 (f s)) ∈ aux_sym_10665 := by
  obtain ⟨-, -, hQ, hR, aux_sym_2202, -⟩ := h4 f hf hfi
  have hQ' : (fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ complexDef_229 := hQ
  have hR' : (fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ complexDef_229 := hR
  obtain ⟨aux_sym_779, h_step_7463, hQe⟩ := hQ'
  obtain ⟨aux_sym_1965, h_step_41516, h_step_52087⟩ := hR'
  have aux_sym_8036 : ∀ s : auxDef_1609, aux_sym_779 s ^ 3 - aux_sym_1965 s ^ 2 ≠ 0 := fun s => by
    have hp := aux_sym_2202 s
    simp only at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = aux_sym_779 s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = aux_sym_1965 s := h_step_52087 s
    rw [← e1, ← e2]
    exact sub_ne_zero.2 hp.2.2.2.1
  change _ ∈ complexDef_229
  refine ⟨fun t => 1728 * aux_sym_779 t ^ 3 / (aux_sym_779 t ^ 3 - aux_sym_1965 t ^ 2), fun t ht => ?_, fun s => ?_⟩
  · have h1 : AnalyticAt ℝ (fun t => aux_sym_779 t ^ 3) t := (h_step_7463 t ht).pow 3
    have h2 : AnalyticAt ℝ (fun t => aux_sym_1965 t ^ 2) t := (h_step_41516 t ht).pow 2
    exact (analyticAt_const.mul h1).div (h1.sub h2) (aux_sym_8036 ⟨t, ht⟩)
  · have hp := aux_sym_2202 s
    simp only [aux_sym_2662.auxDef_2825] at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = aux_sym_779 s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = aux_sym_1965 s := h_step_52087 s
    show aux_sym_2662.aux_sym_5590 (f s) = 1728 * aux_sym_779 s ^ 3 / (aux_sym_779 s ^ 3 - aux_sym_1965 s ^ 2)
    rw [← hp.2.2.2.2, e1, e2]

theorem le_of_intermediate_field_lem_7 {C F : Type} [Field C] [Field F] [Algebra C F] (A B : Set F)
    (h : ∀ a ∈ A, a ∈ IntermediateField.adjoin C B) : aux_sym_2662.aux_sym_332 C A ≤ B.encard := by
  have h1 := aux_sym_2662.S.IntermediateFieldMvpolyNs13.aux_lem_24910 C F A B (fun a ha =>
    isAlgebraic_algebraMap (⟨a, h a ha⟩ : IntermediateField.adjoin C B))
  unfold aux_sym_2662.aux_sym_332 at h1 ⊢
  calc (AlgebraicIndependent.matroid C F).eRk A
      ≤ (AlgebraicIndependent.matroid C F).eRk (A ∪ B) := Matroid.eRk_mono _ Set.subset_union_left
    _ = (AlgebraicIndependent.matroid C F).eRk B := h1
    _ ≤ B.encard := Matroid.eRk_le_encard _ _

theorem aux_sym_5565 {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F) :
    aux_sym_2662.aux_sym_332 C A ≤ A.encard := Matroid.eRk_le_encard _ _


def aux_sym_410 (f : auxDef_1609 → ℂ) : auxDef_1609 → ℂ := fun s => 2 * Real.pi * Complex.I * f s / 12

def aux_sym_8653 (E : UpperHalfPlane → ℂ) (f : auxDef_1609 → ℂ) : auxDef_1609 → ℂ :=
  fun s => if h : 0 < (f s).im then E ⟨f s, h⟩ else 0

theorem eq_of_complex_lem_769 (E : UpperHalfPlane → ℂ) {f : auxDef_1609 → ℂ} (hfi : ∀ s, 0 < (f s).im) :
    aux_sym_8653 E f = fun s => E ⟨f s, hfi s⟩ := by
  funext s
  simp only [aux_sym_8653, dif_pos (hfi s)]

theorem eq_of_derivation_alg_hom_lem_10 (aux_sym_1531 : Derivation ℂ aux_sym_67 aux_sym_67)
    (h_step_47264 : ∀ f : aux_sym_10665, ∃ g : aux_sym_10665, (g : auxDef_1609 → ℂ) = aux_decl_179 f ∧
      aux_sym_1531 (algebraMap aux_sym_10665 aux_sym_67 f) = algebraMap aux_sym_10665 aux_sym_67 g) {f : auxDef_1609 → ℂ} (hf : f ∈ aux_sym_10665) :
    aux_decl_179 f ∈ aux_sym_10665 ∧ aux_sym_1531 (toM f) = toM (aux_decl_179 f) := by
  obtain ⟨g, hg1, hg2⟩ := h_step_47264 ⟨f, hf⟩
  have hm : aux_decl_179 f ∈ aux_sym_10665 := hg1 ▸ g.2
  refine ⟨hm, ?_⟩
  rw [alg_hom_eq_of_complex_lem hf, hg2, alg_hom_eq_of_complex_lem hm]
  congr 1
  exact Subtype.ext hg1

theorem ne_zero_of_derivation_alg_hom_lem_2 [IsDomain aux_sym_10665] (h4 : aux_sym_9861) (aux_sym_1531 : Derivation ℂ aux_sym_67 aux_sym_67)
    (h_step_47264 : ∀ f : aux_sym_10665, ∃ g : aux_sym_10665, (g : auxDef_1609 → ℂ) = aux_decl_179 f ∧
      aux_sym_1531 (algebraMap aux_sym_10665 aux_sym_67 f) = algebraMap aux_sym_10665 aux_sym_67 g) {f : auxDef_1609 → ℂ} (hf : f ∈ aux_sym_10665)
    (hfi : ∀ s, 0 < (f s).im) :
    aux_sym_410 f ∈ aux_sym_10665 ∧
    aux_sym_1531 (toM (aux_sym_8653 EisensteinSeries.E2 f)) = aux_sym_1531 (toM (aux_sym_410 f)) *
      (toM (aux_sym_8653 EisensteinSeries.E2 f) ^ 2 - toM (aux_sym_8653 (⇑ModularForm.E₄) f)) ∧
    aux_sym_1531 (toM (aux_sym_8653 (⇑ModularForm.E₄) f)) = aux_sym_1531 (toM (aux_sym_410 f)) *
      (4 * (toM (aux_sym_8653 EisensteinSeries.E2 f) * toM (aux_sym_8653 (⇑ModularForm.E₄) f) -
        toM (aux_sym_8653 (⇑ModularForm.E₆) f))) ∧
    aux_sym_1531 (toM (aux_sym_8653 (⇑ModularForm.E₆) f)) = aux_sym_1531 (toM (aux_sym_410 f)) *
      (6 * (toM (aux_sym_8653 EisensteinSeries.E2 f) * toM (aux_sym_8653 (⇑ModularForm.E₆) f) -
        toM (aux_sym_8653 (⇑ModularForm.E₄) f) ^ 2)) ∧
    toM (aux_sym_8653 (⇑ModularForm.E₄) f) ^ 3 - toM (aux_sym_8653 (⇑ModularForm.E₆) f) ^ 2 ≠ 0 ∧
    toM (fun s => aux_sym_2662.aux_sym_5590 (f s)) = 1728 * toM (aux_sym_8653 (⇑ModularForm.E₄) f) ^ 3 /
      (toM (aux_sym_8653 (⇑ModularForm.E₄) f) ^ 3 - toM (aux_sym_8653 (⇑ModularForm.E₆) f) ^ 2) := by
  obtain ⟨ht, hP, hQ, hR, aux_sym_2202, -⟩ := h4 f hf hfi
  simp only [eq_of_complex_lem_769 _ hfi]
  have ht' : aux_sym_410 f ∈ aux_sym_10665 := ht
  set t0 : auxDef_1609 → ℂ := aux_sym_410 f with aux_sym_9449
  set P0 : auxDef_1609 → ℂ := fun s => EisensteinSeries.E2 ⟨f s, hfi s⟩ with hP0
  set aux_sym_9284 : auxDef_1609 → ℂ := fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) with h_step_17208
  set aux_sym_7579 : auxDef_1609 → ℂ := fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) with h_step_12408
  have h_step_32494 : ∀ s, aux_decl_179 P0 s = aux_decl_179 t0 s * (P0 s ^ 2 - aux_sym_9284 s) ∧
      aux_decl_179 aux_sym_9284 s = aux_decl_179 t0 s * (4 * (P0 s * aux_sym_9284 s - aux_sym_7579 s)) ∧
      aux_decl_179 aux_sym_7579 s = aux_decl_179 t0 s * (6 * (P0 s * aux_sym_7579 s - aux_sym_9284 s ^ 2)) ∧ aux_sym_9284 s ^ 3 ≠ aux_sym_7579 s ^ 2 ∧
      1728 * aux_sym_9284 s ^ 3 / (aux_sym_9284 s ^ 3 - aux_sym_7579 s ^ 2) = aux_sym_2662.aux_sym_5590 (f s) := fun s => by
    have h := aux_sym_2202 s
    simp only [aux_sym_2662.auxDef_2825] at h
    exact h
  obtain ⟨hdt, h_step_21322⟩ := eq_of_derivation_alg_hom_lem_10 aux_sym_1531 h_step_47264 ht'
  obtain ⟨hdP, h_step_42762⟩ := eq_of_derivation_alg_hom_lem_10 aux_sym_1531 h_step_47264 hP
  obtain ⟨h_step_2756, h_step_36950⟩ := eq_of_derivation_alg_hom_lem_10 aux_sym_1531 h_step_47264 hQ
  obtain ⟨hdR, h_step_3064⟩ := eq_of_derivation_alg_hom_lem_10 aux_sym_1531 h_step_47264 hR
  have aux_sym_2418 : aux_decl_179 P0 = aux_decl_179 t0 * (P0 ^ 2 - aux_sym_9284) := funext fun s => (h_step_32494 s).1
  have aux_sym_1855 : aux_decl_179 aux_sym_9284 = aux_decl_179 t0 * ((fun _ => (4 : ℂ)) * (P0 * aux_sym_9284 - aux_sym_7579)) :=
    funext fun s => (h_step_32494 s).2.1
  have aux_sym_3783 : aux_decl_179 aux_sym_7579 = aux_decl_179 t0 * ((fun _ => (6 : ℂ)) * (P0 * aux_sym_7579 - aux_sym_9284 ^ 2)) :=
    funext fun s => (h_step_32494 s).2.2.1
  have aux_sym_8036 : aux_sym_9284 ^ 3 - aux_sym_7579 ^ 2 ≠ 0 := by
    intro h
    have h1 := congrFun h ⟨1 / 2, by norm_num, by norm_num⟩
    exact (h_step_32494 _).2.2.2.1 (sub_eq_zero.1 h1)
  have hj := mem_of_complex_lem_87 h4 hf hfi
  have hQR : aux_sym_9284 ^ 3 - aux_sym_7579 ^ 2 ∈ aux_sym_10665 := aux_sym_10665.sub_mem (aux_sym_10665.pow_mem hQ 3) (aux_sym_10665.pow_mem hR 2)
  refine ⟨ht', ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_step_42762, aux_sym_2418, eq_of_complex_lem_199 hdt (aux_sym_10665.sub_mem (aux_sym_10665.pow_mem hP 2) hQ), eq_of_complex_lem_822 (aux_sym_10665.pow_mem hP 2) hQ,
      eq_of_complex_lem_689 hP, h_step_21322]
  · rw [h_step_36950, aux_sym_1855, eq_of_complex_lem_199 hdt (aux_sym_10665.mul_mem (aux_sym_5914 4) (aux_sym_10665.sub_mem (aux_sym_10665.mul_mem hP hQ) hR)),
      eq_of_complex_lem_199 (aux_sym_5914 4) (aux_sym_10665.sub_mem (aux_sym_10665.mul_mem hP hQ) hR), alg_hom_complex_eq_lem_4,
      eq_of_complex_lem_822 (aux_sym_10665.mul_mem hP hQ) hR, eq_of_complex_lem_199 hP hQ, h_step_21322, map_ofNat]
  · rw [h_step_3064, aux_sym_3783, eq_of_complex_lem_199 hdt (aux_sym_10665.mul_mem (aux_sym_5914 6) (aux_sym_10665.sub_mem (aux_sym_10665.mul_mem hP hR)
      (aux_sym_10665.pow_mem hQ 2))), eq_of_complex_lem_199 (aux_sym_5914 6) (aux_sym_10665.sub_mem (aux_sym_10665.mul_mem hP hR) (aux_sym_10665.pow_mem hQ 2)),
      alg_hom_complex_eq_lem_4, eq_of_complex_lem_822 (aux_sym_10665.mul_mem hP hR) (aux_sym_10665.pow_mem hQ 2), eq_of_complex_lem_199 hP hR, eq_of_complex_lem_689 hQ, h_step_21322,
      map_ofNat]
  · rw [← eq_of_complex_lem_689 hQ, ← eq_of_complex_lem_689 hR, ← eq_of_complex_lem_822 (aux_sym_10665.pow_mem hQ 3) (aux_sym_10665.pow_mem hR 2)]
    intro h
    exact aux_sym_8036 ((iff_of_complex_lem_112 hQR).1 h)
  · have hne' : toM (aux_sym_9284 ^ 3 - aux_sym_7579 ^ 2) ≠ 0 := fun h => aux_sym_8036 ((iff_of_complex_lem_112 hQR).1 h)
    rw [← eq_of_complex_lem_689 hQ, ← eq_of_complex_lem_689 hR, ← eq_of_complex_lem_822 (aux_sym_10665.pow_mem hQ 3) (aux_sym_10665.pow_mem hR 2), eq_div_iff hne',
      ← eq_of_complex_lem_199 hj hQR, show (1728 : aux_sym_67) = algebraMap ℂ aux_sym_67 1728 from (map_ofNat _ _).symm,
      ← alg_hom_complex_eq_lem_4, ← eq_of_complex_lem_199 (aux_sym_5914 _) (aux_sym_10665.pow_mem hQ 3),
      iff_of_complex_lem_35 (aux_sym_10665.mul_mem hj hQR) (aux_sym_10665.mul_mem (aux_sym_5914 _) (aux_sym_10665.pow_mem hQ 3))]
    funext s
    have h1 := (h_step_32494 s).2.2.2.2
    have h2 : aux_sym_9284 s ^ 3 - aux_sym_7579 s ^ 2 ≠ 0 := sub_ne_zero.2 (h_step_32494 s).2.2.2.1
    show aux_sym_2662.aux_sym_5590 (f s) * (aux_sym_9284 s ^ 3 - aux_sym_7579 s ^ 2) = 1728 * aux_sym_9284 s ^ 3
    rw [← h1, div_mul_cancel₀ _ h2]

section aux_sym_7778

variable {n : ℕ}

def aux_sym_2350 (ζ : ℕ → Fin n → auxDef_1609 → ℂ) (i : Fin n) : aux_sym_2662.Z.aux_sym_348 aux_sym_67 :=
  ((fun m => toM (ζ m i) : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67)
def aux_sym_7642 (ζ : ℕ → Fin n → auxDef_1609 → ℂ) (i : Fin n) : aux_sym_2662.Z.aux_sym_348 aux_sym_67 :=
  ((fun m => toM (aux_sym_410 (ζ m i)) : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67)
def aux_sym_10767 (ζ : ℕ → Fin n → auxDef_1609 → ℂ) (i : Fin n) : aux_sym_2662.Z.aux_sym_348 aux_sym_67 :=
  ((fun m => toM (aux_sym_8653 EisensteinSeries.E2 (ζ m i)) : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67)
def aux_sym_883 (ζ : ℕ → Fin n → auxDef_1609 → ℂ) (i : Fin n) : aux_sym_2662.Z.aux_sym_348 aux_sym_67 :=
  ((fun m => toM (aux_sym_8653 (⇑ModularForm.E₄) (ζ m i)) : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67)
def aux_sym_533 (ζ : ℕ → Fin n → auxDef_1609 → ℂ) (i : Fin n) : aux_sym_2662.Z.aux_sym_348 aux_sym_67 :=
  ((fun m => toM (aux_sym_8653 (⇑ModularForm.E₆) (ζ m i)) : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67)
def aux_sym_2423 (ζ : ℕ → Fin n → auxDef_1609 → ℂ) (i : Fin n) : aux_sym_2662.Z.aux_sym_348 aux_sym_67 :=
  ((fun m => toM (fun s => aux_sym_2662.aux_sym_5590 (ζ m i s)) : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67)

end aux_sym_7778

theorem aux_lem_20686 {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : aux_sym_2662.aux_sym_332 C {u, v} ≤ 1) : ¬ AlgebraicIndependent C ![u, v] := by
  intro hind
  have huv : u ≠ v := by
    intro e
    have aux_sym_3145 := hind.injective (show ![u, v] 0 = ![u, v] 1 by simp [e])
    exact absurd aux_sym_3145 (by decide)
  have h1 : AlgebraicIndependent C (fun i : (Set.univ : Set (Fin 2)) => ![u, v] i) :=
    hind.comp (fun i : (Set.univ : Set (Fin 2)) => i.1) Subtype.val_injective
  have h2 := (aux_sym_2662.S.IntermediateFieldMvpolyNs13.comap_iff_lem (C := C) ![u, v] Set.univ).2 h1
  rw [Matroid.comap_indep_iff] at h2
  have e : ![u, v] '' Set.univ = {u, v} := by
    ext y
    simp [eq_comm]
    tauto
  rw [e] at h2
  have h3 := h2.1.eRk_eq_encard
  rw [Set.encard_pair huv] at h3
  unfold aux_sym_2662.aux_sym_332 at h
  rw [h3] at h
  norm_num at h

theorem alg_hom_lem_145 {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (h : AlgebraicIndependent C ![u, v]) :
    AlgebraicIndependent C ![algebraMap C F c * u, algebraMap C F c * v] := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have key : MvPolynomial.aeval ![u, v]
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) = 0 := by
    rw [MvPolynomial.aeval_bind₁]
    have e : (fun i => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X i)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      funext j
      fin_cases j <;> simp
    rw [e]
    exact hp
  have h0 := h _ key
  have e : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
    funext j
    rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
      ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
  have hp' : p = MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) := by
    rw [MvPolynomial.bind₁_bind₁, e, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  rw [hp', h0, map_zero]

theorem mvpoly_sum_le_of_complex_lem (S : Finset (Fin 2 →₀ ℕ)) (c : (Fin 2 →₀ ℕ) → ℂ) (j : Fin 2) :
    (∑ s ∈ S, MvPolynomial.monomial s (c s)).degreeOf j ≤ S.sup (fun s => s j) := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro t ht
  have h1 := MvPolynomial.support_sum ht
  rw [Finset.mem_biUnion] at h1
  obtain ⟨s, hs, aux_sym_1270⟩ := h1
  have h2 := MvPolynomial.support_monomial_subset aux_sym_1270
  rw [Finset.mem_singleton] at h2
  subst h2
  exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s j) hs

theorem mvpoly_alg_hom_ne_zero_lem_12 [IsDomain aux_sym_10665] (h_step_1831 : mvpolyAlgHomEventuallyDef) (w : ℕ → Fin 2 → aux_sym_67)
    (G : MvPolynomial (Fin 2) (aux_sym_2662.Z.aux_sym_348 ℂ)) (hG : G ≠ 0)
    (h0 : MvPolynomial.eval₂ (ringHomFilterDef (algebraMap ℂ aux_sym_67))
      (fun j => ((fun m => w m j : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67)) G = 0) :
    ∃ c : (Fin 2 →₀ ℕ) → ℕ → ℂ, ∀ᶠ m in hyp,
      (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) ≠ 0 ∧
      MvPolynomial.eval₂ (algebraMap ℂ aux_sym_67) (w m)
        (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) = 0 := by
  have hrep : ∀ g : aux_sym_2662.Z.aux_sym_348 ℂ, ∃ f : ℕ → ℂ, ((f : ℕ → ℂ) : aux_sym_2662.Z.aux_sym_348 ℂ) = g := fun g =>
    Filter.Germ.inductionOn g (fun f => ⟨f, rfl⟩)
  choose c hc using fun s => hrep (G.coeff s)
  have h_step_22058 : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : aux_sym_2662.Z.aux_sym_348 ℂ)) = G := by
    simp only [hc]
    exact (MvPolynomial.as_sum G).symm
  obtain ⟨e1, e2⟩ := h_step_1831 ℂ aux_sym_67 (Fin 2) G.support c w
  have hG' : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : aux_sym_2662.Z.aux_sym_348 ℂ)) ≠ 0 := by
    rw [h_step_22058]; exact hG
  have h_step_51736 : MvPolynomial.eval₂ (ringHomFilterDef (algebraMap ℂ aux_sym_67))
      (fun j => ((fun m => w m j : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67))
      (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : aux_sym_2662.Z.aux_sym_348 ℂ)) = 0 := by
    rw [h_step_22058]; exact h0
  exact ⟨c, ((e1.1 hG').and (e2.1 h_step_51736)).mono fun m hm => hm⟩

theorem mvpoly_eval_eq_zero_of_alg_hom_lem {fa fb : auxDef_1609 → ℂ} (ha : fa ∈ aux_sym_10665) (hb : fb ∈ aux_sym_10665)
    (P : MvPolynomial (Fin 2) ℂ)
    (h : MvPolynomial.eval₂ (algebraMap ℂ aux_sym_67) ![toM fa, toM fb] P = 0) :
    ∀ s, MvPolynomial.eval ![fa s, fb s] P = 0 := by
  have hf : ∀ j, (![fa, fb] : Fin 2 → auxDef_1609 → ℂ) j ∈ aux_sym_10665 := by
    intro j
    fin_cases j
    exacts [ha, hb]
  obtain ⟨hm, he⟩ := mvpoly_alg_hom_mem_lem P ![fa, fb] hf
  have e1 : (fun j => toM ((![fa, fb] : Fin 2 → auxDef_1609 → ℂ) j)) = ![toM fa, toM fb] := by
    funext j
    fin_cases j <;> rfl
  rw [e1, h] at he
  have h0 := (iff_of_complex_lem_112 hm).1 he.symm
  intro s
  have h2 : MvPolynomial.eval (fun j => (![fa, fb] : Fin 2 → auxDef_1609 → ℂ) j s) P = 0 := congrFun h0 s
  have e2 : (fun j => (![fa, fb] : Fin 2 → auxDef_1609 → ℂ) j s) = ![fa s, fb s] := by
    funext j
    fin_cases j <;> rfl
  rwa [e2] at h2

theorem aux_sym_10524 [IsDomain aux_sym_10665] (h_step_38720 : aux_sym_2662.derivationAlgHomCardDef_2) (h2b : aux_sym_6878) (h_step_53852 : derivationAlgHomFilterDef) (h_step_1831 : mvpolyAlgHomEventuallyDef)
    (h2f : eventuallyDef_14) (h_step_16821 : derivationLocalizationAlgHomDef_3) (h4 : aux_sym_9861) (aux_sym_9572 : AuxNs475) {n : ℕ} (U : Finset (Fin n)) (hU : U.Nonempty)
    (ζ : ℕ → Fin n → auxDef_1609 → ℂ)
    (hg : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ aux_sym_10665 ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s') :
    letI : Algebra (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) := (ringHomFilterDef (algebraMap ℂ aux_sym_67)).toAlgebra
    ((U.card : ℕ∞) + 1 ≤ aux_sym_2662.aux_sym_332 (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_7642 ζ '' ↑U) + aux_sym_2662.aux_sym_332 (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2423 ζ '' ↑U)) ∨
      ∃ i ∈ U, ∃ k ∈ U, i ≠ k ∧ ∃ N : ℕ, ∀ᶠ m in hyp, ∀ s,
        complexDef_349 N (aux_sym_2662.aux_sym_5590 (ζ m i s)) (aux_sym_2662.aux_sym_5590 (ζ m k s)) := by
  letI : Algebra (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) := (ringHomFilterDef (algebraMap ℂ aux_sym_67)).toAlgebra
  have h_step_52985 : ∃ D : Derivation ℂ aux_sym_67 aux_sym_67, (∀ f : aux_sym_10665, ∃ g : aux_sym_10665, (g : auxDef_1609 → ℂ) = aux_decl_179 f ∧
      D (algebraMap aux_sym_10665 aux_sym_67 f) = algebraMap aux_sym_10665 aux_sym_67 g) ∧
      ∀ u : aux_sym_67, D u = 0 → ∃ c : ℂ, algebraMap ℂ aux_sym_67 c = u := by
    unfold derivationLocalizationAlgHomDef_3 at h_step_16821
    exact h_step_16821
  obtain ⟨aux_sym_1531, h_step_47264, h_step_41247⟩ := h_step_52985
  have aux_sym_5181 : ∀ f : aux_sym_2662.Z.aux_sym_348 aux_sym_67, Filter.Germ.map aux_sym_1531 f = 0 → ∃ c : aux_sym_2662.Z.aux_sym_348 ℂ, algebraMap (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) c = f :=
    fun f hf => h_step_53852 ℂ aux_sym_67 aux_sym_1531 h_step_41247 f hf
  haveI : IsAlgClosed (aux_sym_2662.Z.aux_sym_348 ℂ) := h2b ℂ
  haveI : CharZero (aux_sym_2662.Z.aux_sym_348 ℂ) := by
    letI : Algebra ℂ (aux_sym_2662.Z.aux_sym_348 ℂ) := ringHomComplexFilterDef.toAlgebra
    exact charZero_of_injective_algebraMap ringHomComplexFilterDef.injective
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h_step_21322 : ∀ i : U, Filter.Germ.map aux_sym_1531 (aux_sym_7642 ζ i.1) ≠ 0 := by
    intro i h0
    rw [aux_sym_7642, Filter.Germ.map_coe, eventually_iff_lem_4] at h0
    obtain ⟨m, hm0, aux_sym_6613⟩ := (h0.and hg).exists
    obtain ⟨hmem, aux_sym_6739, s, s', hss⟩ := aux_sym_6613 i.1 i.2
    have ht := (ne_zero_of_derivation_alg_hom_lem_2 h4 aux_sym_1531 h_step_47264 hmem aux_sym_6739).1
    have h_step_54061 : aux_sym_1531 (toM (aux_sym_410 (ζ m i.1))) = 0 := hm0
    obtain ⟨c, hc⟩ := h_step_41247 _ h_step_54061
    rw [← alg_hom_complex_eq_lem_4, iff_of_complex_lem_35 (aux_sym_5914 c) ht] at hc
    apply hss
    have e1 := congrFun hc s
    have e2 := congrFun hc s'
    simp only [aux_sym_410] at e1 e2
    have aux_sym_7858 : 2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s / 12 =
        2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s' / 12 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at aux_sym_7858
    exact mul_left_cancel₀ hκ aux_sym_7858
  have hQR : ∀ i : U, aux_sym_883 ζ i.1 ^ 3 ≠ aux_sym_533 ζ i.1 ^ 2 := by
    intro i h0
    rw [aux_sym_883, aux_sym_533, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_pow, Filter.Germ.coe_eq] at h0
    obtain ⟨m, hm0, aux_sym_6613⟩ := (h0.and hg).exists
    obtain ⟨hmem, aux_sym_6739, -⟩ := aux_sym_6613 i.1 i.2
    have h1 := (ne_zero_of_derivation_alg_hom_lem_2 h4 aux_sym_1531 h_step_47264 hmem aux_sym_6739).2.2.2.2.1
    exact h1 (sub_eq_zero.2 hm0)
  have h_step_6129 : (4 : aux_sym_2662.Z.aux_sym_348 aux_sym_67) = ((fun _ => (4 : aux_sym_67) : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67) := rfl
  have h_step_25839 : (6 : aux_sym_2662.Z.aux_sym_348 aux_sym_67) = ((fun _ => (6 : aux_sym_67) : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67) := rfl
  have h1728 : (1728 : aux_sym_2662.Z.aux_sym_348 aux_sym_67) = ((fun _ => (1728 : aux_sym_67) : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67) := rfl
  have heqs : ∀ i : U, Filter.Germ.map aux_sym_1531 (aux_sym_10767 ζ i.1) =
        Filter.Germ.map aux_sym_1531 (aux_sym_7642 ζ i.1) * (aux_sym_10767 ζ i.1 ^ 2 - aux_sym_883 ζ i.1) ∧
      Filter.Germ.map aux_sym_1531 (aux_sym_883 ζ i.1) =
        Filter.Germ.map aux_sym_1531 (aux_sym_7642 ζ i.1) * (4 * (aux_sym_10767 ζ i.1 * aux_sym_883 ζ i.1 - aux_sym_533 ζ i.1)) ∧
      Filter.Germ.map aux_sym_1531 (aux_sym_533 ζ i.1) =
        Filter.Germ.map aux_sym_1531 (aux_sym_7642 ζ i.1) * (6 * (aux_sym_10767 ζ i.1 * aux_sym_533 ζ i.1 - aux_sym_883 ζ i.1 ^ 2)) := by
    intro i
    simp only [aux_sym_10767, aux_sym_7642, aux_sym_883, aux_sym_533, Filter.Germ.map_coe, h_step_6129, h_step_25839, ← Filter.Germ.coe_pow,
      ← Filter.Germ.coe_sub, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    refine ⟨hg.mono fun m hm => ?_, hg.mono fun m hm => ?_, hg.mono fun m hm => ?_⟩
    · exact (ne_zero_of_derivation_alg_hom_lem_2 h4 aux_sym_1531 h_step_47264 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.1
    · exact (ne_zero_of_derivation_alg_hom_lem_2 h4 aux_sym_1531 h_step_47264 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.1
    · exact (ne_zero_of_derivation_alg_hom_lem_2 h4 aux_sym_1531 h_step_47264 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.1
  have h_step_20570 : ∀ i : U, aux_sym_2662.auxDef_2825 (fun i : U => aux_sym_883 ζ i.1) (fun i : U => aux_sym_533 ζ i.1) i = aux_sym_2423 ζ i.1 := by
    intro i
    simp only [aux_sym_2662.auxDef_2825, aux_sym_883, aux_sym_533, aux_sym_2423, h1728, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_div, Filter.Germ.coe_eq]
    exact hg.mono fun m hm =>
      ((ne_zero_of_derivation_alg_hom_lem_2 h4 aux_sym_1531 h_step_47264 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.2.2).symm
  haveI : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  letI : Module (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) := Algebra.toModule
  rcases h_step_38720 (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67)
      { toFun := Filter.Germ.map aux_sym_1531
        map_add' := fun x y => Filter.Germ.inductionOn₂ x y fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => aux_sym_1531.map_add (f m) (g m))
        map_smul' := fun c x => Filter.Germ.inductionOn₂ c x fun c f =>
          congrArg Filter.Germ.ofFun (funext fun m => by
            show aux_sym_1531 (algebraMap ℂ aux_sym_67 (c m) * f m) = algebraMap ℂ aux_sym_67 (c m) * aux_sym_1531 (f m)
            rw [← Algebra.smul_def, aux_sym_1531.map_smul, Algebra.smul_def])
        map_one_eq_zero' := congrArg Filter.Germ.ofFun (funext fun _ => aux_sym_1531.map_one_eq_zero)
        leibniz' := fun a b => Filter.Germ.inductionOn₂ a b fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => aux_sym_1531.leibniz (f m) (g m)) } aux_sym_5181 U (fun i => aux_sym_7642 ζ i.1) (fun i => aux_sym_10767 ζ i.1)
      (fun i => aux_sym_883 ζ i.1) (fun i => aux_sym_533 ζ i.1) h_step_21322 hQR heqs with h1 | ⟨i, k, hik, h_step_16153, hrX⟩
  · left
    have e1 : Set.range (fun i : U => aux_sym_7642 ζ i.1) = aux_sym_7642 ζ '' ↑U := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    have e2 : Set.range (aux_sym_2662.auxDef_2825 (fun i : U => aux_sym_883 ζ i.1) (fun i : U => aux_sym_533 ζ i.1)) =
        aux_sym_2423 ζ '' ↑U := by
      rw [show aux_sym_2662.auxDef_2825 (fun i : U => aux_sym_883 ζ i.1) (fun i : U => aux_sym_533 ζ i.1) =
        fun i : U => aux_sym_2423 ζ i.1 from funext h_step_20570]
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [e1, e2, Fintype.card_coe] at h1
    exact h1
  · right
    refine ⟨i.1, i.2, k.1, k.2, fun h => hik (Subtype.ext h), ?_⟩
    rw [h_step_20570, h_step_20570] at hrX
    have hY := aux_lem_20686 _ _ hrX
    have h_step_15173 := aux_lem_20686 _ _ h_step_16153
    have hκ' : (ringHomComplexFilterDef (2 * Real.pi * Complex.I / 12) : aux_sym_2662.Z.aux_sym_348 ℂ) ≠ 0 := by
      rw [map_ne_zero]
      exact div_ne_zero hκ (by norm_num)
    have h_step_37116 : ∀ j : Fin n, (∀ᶠ m in hyp, ζ m j ∈ aux_sym_10665) →
        aux_sym_7642 ζ j = algebraMap (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) (ringHomComplexFilterDef (2 * Real.pi * Complex.I / 12)) * aux_sym_2350 ζ j := by
      intro j hj
      have e : algebraMap (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) (ringHomComplexFilterDef (2 * Real.pi * Complex.I / 12)) =
          ((fun _ => algebraMap ℂ aux_sym_67 (2 * Real.pi * Complex.I / 12) : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67) := rfl
      rw [e, aux_sym_7642, aux_sym_2350, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
      refine hj.mono fun m hm => ?_
      show toM (aux_sym_410 (ζ m j)) = algebraMap ℂ aux_sym_67 (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
      rw [← alg_hom_complex_eq_lem_4, ← eq_of_complex_lem_199 (aux_sym_5914 _) hm]
      congr 1
      funext s
      simp only [aux_sym_410, Pi.mul_apply]
      ring
    have hi : ∀ᶠ m in hyp, ζ m i.1 ∈ aux_sym_10665 := hg.mono fun m hm => (hm i.1 i.2).1
    have hk : ∀ᶠ m in hyp, ζ m k.1 ∈ aux_sym_10665 := hg.mono fun m hm => (hm k.1 k.2).1
    have aux_sym_5944 : ¬ AlgebraicIndependent (aux_sym_2662.Z.aux_sym_348 ℂ) ![aux_sym_2350 ζ i.1, aux_sym_2350 ζ k.1] := by
      intro hind
      apply h_step_15173
      have h5 := alg_hom_lem_145 _ hκ' _ _ hind
      rwa [← h_step_37116 i.1 hi, ← h_step_37116 k.1 hk] at h5
    rw [algebraicIndependent_iff] at hY aux_sym_5944
    push Not at hY aux_sym_5944
    obtain ⟨G, h_step_41509, h_step_42222⟩ := hY
    obtain ⟨H, h_step_8519, h_step_34586⟩ := aux_sym_5944
    rw [MvPolynomial.aeval_def] at h_step_41509 h_step_8519
    obtain ⟨cG, aux_sym_4071⟩ := mvpoly_alg_hom_ne_zero_lem_12 h_step_1831 (fun m => ![toM (fun s => aux_sym_2662.aux_sym_5590 (ζ m i.1 s)),
      toM (fun s => aux_sym_2662.aux_sym_5590 (ζ m k.1 s))]) G h_step_42222 (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (fun s => aux_sym_2662.aux_sym_5590 (ζ m i.1 s)),
            toM (fun s => aux_sym_2662.aux_sym_5590 (ζ m k.1 s))] : Fin 2 → aux_sym_67) j : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67)) =
            ![aux_sym_2423 ζ i.1, aux_sym_2423 ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact h_step_41509)
    obtain ⟨cH, h_step_39626⟩ := mvpoly_alg_hom_ne_zero_lem_12 h_step_1831 (fun m => ![toM (ζ m i.1), toM (ζ m k.1)]) H h_step_34586 (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (ζ m i.1), toM (ζ m k.1)] : Fin 2 → aux_sym_67) j :
            ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67)) = ![aux_sym_2350 ζ i.1, aux_sym_2350 ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact h_step_8519)
    have hfin : ∀ᶠ m in hyp, ∃ N : Fin (G.support.sup (fun s => s 1) + 1),
        ∀ s, complexDef_349 N.1 (aux_sym_2662.aux_sym_5590 (ζ m i.1 s)) (aux_sym_2662.aux_sym_5590 (ζ m k.1 s)) := by
      refine (aux_sym_4071.and (h_step_39626.and hg)).mono fun m hm => ?_
      obtain ⟨⟨h_step_18201, h_step_40784⟩, ⟨h_step_5908, h_step_22721⟩, hm⟩ := hm
      obtain ⟨hmi, h_step_37991, h_step_55114⟩ := hm i.1 i.2
      obtain ⟨aux_sym_1068, h_step_22797, h_step_2640⟩ := hm k.1 k.2
      obtain ⟨N, h_step_41110, hN⟩ := aux_sym_9572 (ζ m i.1) (ζ m k.1) hmi aux_sym_1068 h_step_37991 h_step_22797 h_step_55114 h_step_2640 _ _ h_step_5908 h_step_18201
        (mvpoly_eval_eq_zero_of_alg_hom_lem hmi aux_sym_1068 _ h_step_22721)
        (mvpoly_eval_eq_zero_of_alg_hom_lem (mem_of_complex_lem_87 h4 hmi h_step_37991) (mem_of_complex_lem_87 h4 aux_sym_1068 h_step_22797) _ h_step_40784)
      exact ⟨⟨N, Nat.lt_succ_of_le (h_step_41110.trans (mvpoly_sum_le_of_complex_lem _ _ 1))⟩, hN⟩
    obtain ⟨N, hN⟩ := aux_lem_2589 h2f hfin
    exact ⟨N.1, hN⟩

theorem aux_sym_2100 {p q : ℤ} {z : ℂ} (hz : 0 < z.im) (h : p ≠ 0 ∨ q ≠ 0) : (p : ℂ) * z + q ≠ 0 := by
  intro h0
  have aux_sym_6739 : (p : ℝ) * z.im = 0 := by
    have h1 := congrArg Complex.im h0
    simpa using h1
  have hp : p = 0 := by
    rcases mul_eq_zero.1 aux_sym_6739 with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  rcases h with h | h
  · exact h hp
  · subst hp
    simp at h0
    exact h h0

theorem ne_zero_of_matrix_det_lem_2 {M : Matrix (Fin 2) (Fin 2) ℤ} (aux_sym_6395 : 0 < M.det) : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
  by_contra h
  push Not at h
  rw [Matrix.det_fin_two, h.1, h.2] at aux_sym_6395
  simp at aux_sym_6395

theorem ne_zero_of_matrix_det_lem_10 {M : Matrix (Fin 2) (Fin 2) ℤ} (aux_sym_6395 : 0 < M.det) : -(M 1 0) ≠ 0 ∨ M 0 0 ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : M 1 0 = 0 := neg_eq_zero.1 h.1
  rw [Matrix.det_fin_two, h1, h.2] at aux_sym_6395
  simp at aux_sym_6395

theorem iff_of_matrix_det_lem {f g : auxDef_1609 → ℂ} (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (aux_sym_6395 : 0 < M.det)
    (hrel : ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))) :
    (∀ s s', f s = f s') ↔ (∀ s s', g s = g s') := by
  have hg : ∀ s, g s = ((M 0 0 : ℂ) * f s + M 0 1) / ((M 1 0 : ℂ) * f s + M 1 1) := fun s =>
    (eq_div_iff (aux_sym_2100 (hfi s) (ne_zero_of_matrix_det_lem_2 aux_sym_6395))).2 (hrel s).symm
  have hf : ∀ s, f s = ((M 1 1 : ℂ) * g s - M 0 1) / (((-(M 1 0) : ℤ) : ℂ) * g s + M 0 0) :=
    fun s => by
      rw [eq_div_iff (aux_sym_2100 (hgi s) (ne_zero_of_matrix_det_lem_10 aux_sym_6395))]
      push_cast
      linear_combination hrel s
  constructor
  · intro h s s'
    rw [hg s, hg s', h s s']
  · intro h s s'
    rw [hf s, hf s', h s s']

theorem alg_hom_complex_eq_of_eventually_lem {n : ℕ} (ζ : ℕ → Fin n → auxDef_1609 → ℂ) (j : Fin n) (hj : ∀ᶠ m in hyp, ζ m j ∈ aux_sym_10665) :
    aux_sym_7642 ζ j = ringHomFilterDef (algebraMap ℂ aux_sym_67) (ringHomComplexFilterDef (2 * Real.pi * Complex.I / 12)) * aux_sym_2350 ζ j := by
  have e : ringHomFilterDef (algebraMap ℂ aux_sym_67) (ringHomComplexFilterDef (2 * Real.pi * Complex.I / 12)) =
      ((fun _ => algebraMap ℂ aux_sym_67 (2 * Real.pi * Complex.I / 12) : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67) := rfl
  rw [e, aux_sym_7642, aux_sym_2350, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
  refine hj.mono fun m hm => ?_
  show toM (aux_sym_410 (ζ m j)) = algebraMap ℂ aux_sym_67 (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
  rw [← alg_hom_complex_eq_lem_4, ← eq_of_complex_lem_199 (aux_sym_5914 _) hm]
  congr 1
  funext s
  simp only [aux_sym_410, Pi.mul_apply]
  ring

theorem complex_of_eventually_lem [IsDomain aux_sym_10665] {n : ℕ} (ζ : ℕ → Fin n → auxDef_1609 → ℂ) (i i0 : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ aux_sym_10665 ∧ ζ m i0 ∈ aux_sym_10665 ∧ ∃ c : ℂ, ∀ s, ζ m i s - ζ m i0 s = c) :
    letI : Algebra (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) := (ringHomFilterDef (algebraMap ℂ aux_sym_67)).toAlgebra
    ∀ K : IntermediateField (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67), aux_sym_2350 ζ i0 ∈ K → aux_sym_2350 ζ i ∈ K := by
  letI : Algebra (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) := (ringHomFilterDef (algebraMap ℂ aux_sym_67)).toAlgebra
  intro K h0
  obtain ⟨cm, aux_sym_7610⟩ := eventually_exists_lem_2 (Q := fun m (c : ℂ) => ζ m i ∈ aux_sym_10665 ∧ ζ m i0 ∈ aux_sym_10665 ∧
    ∀ s, ζ m i s - ζ m i0 s = c) (h.mono fun m ⟨h1, h2, c, hc⟩ => ⟨c, h1, h2, hc⟩)
  have e : aux_sym_2350 ζ i = aux_sym_2350 ζ i0 + algebraMap (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) ((cm : ℕ → ℂ) : aux_sym_2662.Z.aux_sym_348 ℂ) := by
    show _ = _ + ((fun m => algebraMap ℂ aux_sym_67 (cm m) : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67)
    rw [aux_sym_2350, aux_sym_2350, ← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    refine aux_sym_7610.mono fun m ⟨h1, h2, hc⟩ => ?_
    show toM (ζ m i) = toM (ζ m i0) + algebraMap ℂ aux_sym_67 (cm m)
    rw [← alg_hom_complex_eq_lem_4, ← eq_of_complex_lem_242 h2 (aux_sym_5914 _), iff_of_complex_lem_35 h1 (aux_sym_10665.add_mem h2 (aux_sym_5914 _))]
    funext s
    simp only [Pi.add_apply]
    linear_combination hc s
  rw [e]
  exact K.add_mem h0 (K.algebraMap_mem _)

theorem complex_of_matrix_det_lem_4 [IsDomain aux_sym_10665] {n : ℕ} (ζ : ℕ → Fin n → auxDef_1609 → ℂ) (i k : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ aux_sym_10665 ∧ ζ m k ∈ aux_sym_10665 ∧ (∀ s, 0 < (ζ m k s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧
        ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ))) :
    letI : Algebra (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) := (ringHomFilterDef (algebraMap ℂ aux_sym_67)).toAlgebra
    ∀ K : IntermediateField (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67), aux_sym_2350 ζ k ∈ K → aux_sym_2350 ζ i ∈ K := by
  letI : Algebra (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) := (ringHomFilterDef (algebraMap ℂ aux_sym_67)).toAlgebra
  intro K hk
  obtain ⟨aux_sym_7426, hgm⟩ := eventually_exists_lem_2 (Q := fun m (g : Matrix (Fin 2) (Fin 2) ℤ) => ζ m i ∈ aux_sym_10665 ∧
    ζ m k ∈ aux_sym_10665 ∧ (∀ s, 0 < (ζ m k s).im) ∧ 0 < g.det ∧
      ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)))
    (h.mono fun m ⟨h1, h2, h3, g, h4, h5⟩ => ⟨g, h1, h2, h3, h4, h5⟩)
  have hcst : ∀ u : ℕ → ℂ, algebraMap (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) ((u : ℕ → ℂ) : aux_sym_2662.Z.aux_sym_348 ℂ) =
      ((fun m => algebraMap ℂ aux_sym_67 (u m) : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67) := fun u => rfl
  have hden : algebraMap (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) ((fun m => (aux_sym_7426 m 0 0 : ℂ) : ℕ → ℂ) : aux_sym_2662.Z.aux_sym_348 ℂ) -
      algebraMap (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) ((fun m => (aux_sym_7426 m 1 0 : ℂ) : ℕ → ℂ) : aux_sym_2662.Z.aux_sym_348 ℂ) * aux_sym_2350 ζ k ≠ 0 := by
    rw [hcst, hcst, aux_sym_2350, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub]
    intro h0
    rw [eventually_iff_lem_4] at h0
    obtain ⟨m, hm0, hm⟩ := (h0.and hgm).exists
    obtain ⟨-, hk', aux_sym_6739, aux_sym_6395, -⟩ := hm
    have hw : algebraMap ℂ aux_sym_10665 (aux_sym_7426 m 0 0 : ℂ) - algebraMap ℂ aux_sym_10665 (aux_sym_7426 m 1 0 : ℂ) *
        (⟨ζ m k, hk'⟩ : aux_sym_10665) ≠ 0 := by
      intro hw0
      have h1 := congrArg (fun w : aux_sym_10665 => (w : auxDef_1609 → ℂ) ⟨1 / 2, by norm_num, by norm_num⟩) hw0
      have h2 : (aux_sym_7426 m 0 0 : ℂ) - (aux_sym_7426 m 1 0 : ℂ) * ζ m k ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := h1
      exact aux_sym_2100 (aux_sym_6739 _) (ne_zero_of_matrix_det_lem_10 aux_sym_6395) (by push_cast; linear_combination h2)
    apply hw
    apply IsFractionRing.injective aux_sym_10665 aux_sym_67
    rw [map_zero, map_sub, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← alg_hom_eq_of_complex_lem hk']
    exact hm0
  have hnum : aux_sym_2350 ζ i * (algebraMap (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) ((fun m => (aux_sym_7426 m 0 0 : ℂ) : ℕ → ℂ) : aux_sym_2662.Z.aux_sym_348 ℂ) -
      algebraMap (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) ((fun m => (aux_sym_7426 m 1 0 : ℂ) : ℕ → ℂ) : aux_sym_2662.Z.aux_sym_348 ℂ) * aux_sym_2350 ζ k) =
      algebraMap (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) ((fun m => (aux_sym_7426 m 1 1 : ℂ) : ℕ → ℂ) : aux_sym_2662.Z.aux_sym_348 ℂ) * aux_sym_2350 ζ k -
      algebraMap (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) ((fun m => (aux_sym_7426 m 0 1 : ℂ) : ℕ → ℂ) : aux_sym_2662.Z.aux_sym_348 ℂ) := by
    rw [hcst, hcst, hcst, hcst, aux_sym_2350, aux_sym_2350, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub, Filter.Germ.coe_eq]
    refine hgm.mono fun m hm => ?_
    obtain ⟨hi, hk', -, -, hrel⟩ := hm
    have hA : (⟨ζ m i, hi⟩ : aux_sym_10665) * (algebraMap ℂ aux_sym_10665 (aux_sym_7426 m 0 0 : ℂ) -
        algebraMap ℂ aux_sym_10665 (aux_sym_7426 m 1 0 : ℂ) * (⟨ζ m k, hk'⟩ : aux_sym_10665)) =
        algebraMap ℂ aux_sym_10665 (aux_sym_7426 m 1 1 : ℂ) * (⟨ζ m k, hk'⟩ : aux_sym_10665) - algebraMap ℂ aux_sym_10665 (aux_sym_7426 m 0 1 : ℂ) := by
      apply Subtype.ext
      funext s
      show ζ m i s * ((aux_sym_7426 m 0 0 : ℂ) - (aux_sym_7426 m 1 0 : ℂ) * ζ m k s) =
        (aux_sym_7426 m 1 1 : ℂ) * ζ m k s - (aux_sym_7426 m 0 1 : ℂ)
      linear_combination hrel s
    have hB := congrArg (algebraMap aux_sym_10665 aux_sym_67) hA
    simp only [map_mul, map_sub, ← IsScalarTower.algebraMap_apply] at hB
    show toM (ζ m i) * (algebraMap ℂ aux_sym_67 _ - algebraMap ℂ aux_sym_67 _ * toM (ζ m k)) =
      algebraMap ℂ aux_sym_67 _ * toM (ζ m k) - algebraMap ℂ aux_sym_67 _
    rw [alg_hom_eq_of_complex_lem hi, alg_hom_eq_of_complex_lem hk']
    exact hB
  rw [(eq_div_iff hden).2 hnum]
  exact K.div_mem (K.sub_mem (K.mul_mem (K.algebraMap_mem _) hk) (K.algebraMap_mem _))
    (K.sub_mem (K.algebraMap_mem _) (K.mul_mem (K.algebraMap_mem _) hk))

def aux_sym_3755 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T aux_sym_1951 : Finset (Fin n)) (a : Fin n → Fin n)
    (aux_sym_4881 : Finset (MvPolynomial (Fin n) K0)) (aux_sym_8863 : Fin n → ℂ)
    (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
    (ζ : Fin n → auxDef_1609 → ℂ) : Prop :=
  AuxNs38 T aux_sym_1951 a aux_sym_8863 ∧
  Disjoint T1 J ∧ I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ aux_sym_1951).image a).card ≤ I.card + T.card ∧
  (∀ i, i ∉ J → b i ∈ T1 ∧ ∃ N : ℕ, complexDef_349 N (x0 i) (x0 (b i))) ∧
  (∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval x0 G = 0 → MvPolynomial.aeval aux_sym_8863 G = 0) ∧
  x0 ∈ aux_sym_2662.mvpolyComplexFinsetDef_5 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) ∧
  (∀ (N : ℕ) (i k : Fin n), complexDef_349 N (x0 i) (x0 k) → complexDef_349 N (aux_sym_8863 i) (aux_sym_8863 k)) ∧
  (∀ i, ζ i ∈ aux_sym_10665) ∧ (∀ i s, 0 < (ζ i s).im) ∧
  (∀ G : MvPolynomial (Fin n) K0,
    (∀ s, MvPolynomial.aeval (fun i => aux_sym_2662.aux_sym_5590 (ζ i s)) G = 0) ↔ MvPolynomial.aeval x0 G = 0) ∧
  (∀ i ∈ I, ∃ s s' : auxDef_1609, ζ i s ≠ ζ i s') ∧
  (∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, ζ i s - ζ i' s = c) ∧
  (∀ (N : ℕ) (i k : Fin n), complexDef_349 N (x0 i) (x0 k) →
    ∀ s, complexDef_349 N (aux_sym_2662.aux_sym_5590 (ζ i s)) (aux_sym_2662.aux_sym_5590 (ζ k s))) ∧
  (∀ (N : ℕ) (i k : Fin n), (∀ s, complexDef_349 N (aux_sym_2662.aux_sym_5590 (ζ i s)) (aux_sym_2662.aux_sym_5590 (ζ k s))) →
    complexDef_349 N (x0 i) (x0 k)) ∧
  (∀ i ∈ J, ∀ s, aux_sym_2662.aux_sym_5590 (ζ i s) = aux_sym_8863 i) ∧
  (∀ i, i ∈ J' ↔ i ∈ J ∨ ∀ s s' : auxDef_1609, ζ i s = ζ i s')


theorem complex_finset_exists_of_intermediate_field_lem (aux_sym_10464 : aux_sym_1183) {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T aux_sym_1951 : Finset (Fin n))
    (a : Fin n → Fin n) (aux_sym_4881 : Finset (MvPolynomial (Fin n) K0)) (aux_sym_8863 : Fin n → ℂ)
    (z : ℝ → Fin n → ℂ) (hS : AuxNs38 T aux_sym_1951 a aux_sym_8863) (h3 : intermediateFieldMvpolyComplexDef_3 K0 T aux_sym_1951 a (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) z aux_sym_8863) :
    ∃ (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
      (ζ : Fin n → auxDef_1609 → ℂ), aux_sym_3755 K0 T aux_sym_1951 a aux_sym_4881 aux_sym_8863 J T1 I b J' x0 ζ := by
  classical
  haveI : Nonempty auxDef_1609 := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨J, T1, I, x0, -, -, h_step_15187, hrel, -, h_step_8570, h_step_11975, hcard, h_step_23525, h_step_47584, hind, halg, hF⟩ := h3
  have hsub : ∀ y, y ∈ ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ (K0 : Set ℂ) ∪
      aux_sym_8863 '' (J : Set (Fin n)) → y ∈ intermediateFieldComplexFinsetDef K0 aux_sym_8863 J :=
    fun y hy => IntermediateField.subset_adjoin ℚ _ hy
  have hQb : algebraicClosure ℚ ℂ ≤ intermediateFieldComplexFinsetDef K0 aux_sym_8863 J := fun y hy => hsub y (Or.inl (Or.inl hy))
  have hK0 : K0 ≤ intermediateFieldComplexFinsetDef K0 aux_sym_8863 J := fun y hy => hsub y (Or.inl (Or.inr hy))
  have hxJ : ∀ i ∈ J, aux_sym_8863 i ∈ intermediateFieldComplexFinsetDef K0 aux_sym_8863 J := fun i hi => hsub _ (Or.inr ⟨i, hi, rfl⟩)
  obtain ⟨ζ, h_step_30234, h_step_39142, h_step_6134, h_step_9059, h_step_18545⟩ := aux_sym_10464 (↥(intermediateFieldComplexFinsetDef K0 aux_sym_8863 J)) n x0 I h_step_11975 hind halg
  let h_step_55939 : K0 →+* intermediateFieldComplexFinsetDef K0 aux_sym_8863 J := (IntermediateField.inclusion hK0).toRingHom
  have aux_sym_5060 : ∀ (v : Fin n → ℂ) (G : MvPolynomial (Fin n) K0),
      MvPolynomial.aeval v (MvPolynomial.map h_step_55939 G) = MvPolynomial.aeval v G := by
    intro v G
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  choose b hb using hrel
  let b' : Fin n → Fin n := fun i => if h : i ∉ J then b i h else i
  refine ⟨J, T1, I, b', J ∪ Finset.univ.filter (fun i => ∀ s s' : auxDef_1609, ζ i s = ζ i s'), x0, ζ,
    hS, h_step_15187, h_step_8570, h_step_11975, hcard, ?_, ?_, h_step_23525, ?_, h_step_30234, h_step_39142, ?_, h_step_9059, h_step_18545, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨aux_sym_6026, N, -, hN⟩ := hb i hi
    have e : b' i = b i hi := dif_pos hi
    rw [e]
    exact ⟨aux_sym_6026, N, hN⟩
  · intro G hG
    rw [← aux_sym_5060 aux_sym_8863 G]
    exact hF _ (by rw [aux_sym_5060]; exact hG)
  · intro N i k hN
    exact of_intermediate_field_mvpoly_lem_7 aux_sym_1422.C.aux_lem_12005 hQb (ι := Unit) (fun _ => x0) aux_sym_8863
      (fun F hF0 => hF F (hF0 ())) N i k (fun _ => hN)
  · intro G
    rw [← aux_sym_5060 x0 G]
    simp only [← aux_sym_5060 _ G]
    exact h_step_6134 _
  · intro N i k hN s
    exact of_intermediate_field_mvpoly_lem_7 aux_sym_1422.C.aux_lem_12005 hQb (ι := Unit) (fun _ => x0)
      (fun i => aux_sym_2662.aux_sym_5590 (ζ i s)) (fun F hF0 => (h_step_6134 F).2 (hF0 ()) s) N i k (fun _ => hN)
  · intro N i k hN
    exact of_intermediate_field_mvpoly_lem_7 aux_sym_1422.C.aux_lem_12005 hQb (ι := auxDef_1609) (fun s i => aux_sym_2662.aux_sym_5590 (ζ i s)) x0
      (fun F hF0 => (h_step_6134 F).1 hF0) N i k hN
  · intro i hi s
    let F : MvPolynomial (Fin n) (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) :=
      MvPolynomial.X i - MvPolynomial.C (⟨aux_sym_8863 i, hxJ i hi⟩ : intermediateFieldComplexFinsetDef K0 aux_sym_8863 J)
    have hc : algebraMap (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) ℂ ⟨aux_sym_8863 i, hxJ i hi⟩ = aux_sym_8863 i := rfl
    have h0 : MvPolynomial.aeval x0 F = 0 := by
      simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc, h_step_47584 i hi, sub_self]
    have h1 := (h_step_6134 F).2 h0 s
    simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc] at h1
    exact sub_eq_zero.1 h1
  · intro i
    simp

theorem mvpoly_aeval_eq_zero_of_intermediate_field_lem_4 {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (aux_sym_4881 : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ) (hy : y ∈ aux_sym_2662.mvpolyComplexFinsetDef_5 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881))
    (G : MvPolynomial (Fin n) K0) (hG : G ∈ Ideal.span (aux_sym_4881 : Set (MvPolynomial (Fin n) K0))) :
    MvPolynomial.aeval y G = 0 := by
  have hle : Ideal.span (aux_sym_4881 : Set (MvPolynomial (Fin n) K0)) ≤
      RingHom.ker (MvPolynomial.aeval y).toRingHom := by
    rw [Ideal.span_le]
    intro G' hG'
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hmem : MvPolynomial.map (algebraMap K0 ℂ) G' ∈ intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881 := by
      unfold intermediateFieldMvpolyAlgHomDef_8
      convert Finset.mem_image_of_mem (MvPolynomial.map (algebraMap K0 ℂ)) hG'
    have h1 := hy _ hmem
    rw [MvPolynomial.eval_map] at h1
    exact h1
  exact hle hG

theorem le_of_alg_hom_lem_12 {K C F : Type} [Field K] [Field C] [Field F] [Algebra K C] [Algebra C F]
    [Algebra K F] [IsScalarTower K C F] (A B : Set F) (hB : B ⊆ Set.range (algebraMap C F)) :
    aux_sym_2662.aux_sym_332 C A + aux_sym_2662.aux_sym_332 K B ≤ aux_sym_2662.aux_sym_332 K (A ∪ B) := by
  rw [aux_sym_2662.S.IntermediateFieldMvpolyNs13.aux_lem_31434 K F A B, add_comm]
  gcongr
  let f : C →+* F := algebraMap C F
  let S : IntermediateField K F :=
    { f.fieldRange with
      algebraMap_mem' := fun k => (RingHom.mem_fieldRange).2
        ⟨algebraMap K C k, (IsScalarTower.algebraMap_apply K C F k).symm⟩ }
  have hle : IntermediateField.adjoin K B ≤ S := IntermediateField.adjoin_le_iff.2 (fun y hy => by
    obtain ⟨c, rfl⟩ := hB hy
    exact (RingHom.mem_fieldRange).2 ⟨c, rfl⟩)
  let e : C ≃+* f.fieldRange := f.rangeRestrictFieldEquiv
  let aux_sym_2052 : IntermediateField.adjoin K B →+* f.fieldRange :=
    { toFun := fun l => ⟨(l : F), hle l.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin K B) C := (e.symm.toRingHom.comp aux_sym_2052).toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin K B) C F :=
    IsScalarTower.of_algebraMap_eq (fun l => by
      show (l : F) = f (e.symm ⟨(l : F), hle l.2⟩)
      have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨(l : F), hle l.2⟩)
      exact h1.symm)
  exact aux_sym_2662.S.IntermediateFieldMvpolyNs13.aux_lem_20051 (IntermediateField.adjoin K B) C F A

theorem mvpoly_alg_hom_iff_of_intermediate_field_lem (h4 : aux_sym_9861) {n : ℕ} {K0 : IntermediateField ℚ ℂ} (ζ : Fin n → auxDef_1609 → ℂ)
    (hA : ∀ i, ζ i ∈ aux_sym_10665) (hIm : ∀ i s, 0 < (ζ i s).im) (G : MvPolynomial (Fin n) K0) :
    MvPolynomial.eval₂ (algebraMap ℂ aux_sym_67) (fun i => toM (fun s => aux_sym_2662.aux_sym_5590 (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) = 0 ↔
      ∀ s, MvPolynomial.aeval (fun i => aux_sym_2662.aux_sym_5590 (ζ i s)) G = 0 := by
  obtain ⟨hmem, heq⟩ : (fun s => MvPolynomial.eval (fun j => aux_sym_2662.aux_sym_5590 (ζ j s))
      (MvPolynomial.map (algebraMap K0 ℂ) G)) ∈ aux_sym_10665 ∧
      MvPolynomial.eval₂ (algebraMap ℂ aux_sym_67) (fun i => toM (fun s => aux_sym_2662.aux_sym_5590 (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) =
        toM (fun s => MvPolynomial.eval (fun j => aux_sym_2662.aux_sym_5590 (ζ j s))
          (MvPolynomial.map (algebraMap K0 ℂ) G)) :=
    mvpoly_alg_hom_mem_lem _ (fun i s => aux_sym_2662.aux_sym_5590 (ζ i s)) (fun i => mem_of_complex_lem_87 h4 (hA i) (hIm i))
  rw [heq, iff_of_complex_lem_112 hmem]
  constructor
  · intro h s
    have h1 := congrFun h s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h1
  · intro h
    funext s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h s

theorem card_le_of_finset_lem_81 {C F : Type} [Field C] [Field F] [Algebra C F] {n : ℕ} (f : Fin n → F)
    (S : Finset (Fin n)) : aux_sym_2662.aux_sym_332 C (f '' ↑S) ≤ S.card :=
  (aux_sym_5565 _).trans ((Set.encard_image_le _ _).trans (Set.encard_coe_eq_coe_finsetCard S).le)

theorem aux_decl_787 (h2b : aux_sym_6878) (h_step_53852 : derivationAlgHomFilterDef) (h_step_1831 : mvpolyAlgHomEventuallyDef) (h2f : eventuallyDef_14) (h3a : auxDef_8390) (h_step_13057 : aux_sym_9337)
    (h_step_16821 : derivationLocalizationAlgHomDef_3) (h4 : aux_sym_9861) (aux_sym_9572 : AuxNs475) (aux_sym_10464 : aux_sym_1183) : aux_sym_10644 := by
  classical
  intro h_step_38720 n h_step_20283 K0 hK0 x r hx T aux_sym_1951 a aux_sym_4881 h_step_19766 h_step_22058 h_step_15124
  haveI : IsDomain aux_sym_10665 := h3a
  letI iC : Algebra (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) := (ringHomFilterDef (algebraMap ℂ aux_sym_67)).toAlgebra
  letI iK : Algebra K0 (aux_sym_2662.Z.aux_sym_348 ℂ) := (ringHomComplexFilterDef.comp (algebraMap K0 ℂ)).toAlgebra
  letI h_step_35172 : Algebra K0 (aux_sym_2662.Z.aux_sym_348 aux_sym_67) :=
    ((ringHomFilterDef (algebraMap ℂ aux_sym_67)).comp (ringHomComplexFilterDef.comp (algebraMap K0 ℂ))).toAlgebra
  haveI h_step_43384 : @IsScalarTower K0 (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have aux_sym_398 : ∀ᶠ m in hyp, ∃ d : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) ×
      (Fin n → Fin n) × Finset (Fin n), ∃ (x0 : Fin n → ℂ) (ζ : Fin n → auxDef_1609 → ℂ),
        aux_sym_3755 K0 T aux_sym_1951 a aux_sym_4881 (x m) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 x0 ζ := by
    refine h_step_15124.mono fun m hm => ?_
    obtain ⟨hS, g, z, -, -, h3⟩ := hm
    obtain ⟨J, T1, I, b, J', x0, ζ, h⟩ := complex_finset_exists_of_intermediate_field_lem aux_sym_10464 K0 T aux_sym_1951 a aux_sym_4881 (x m) z hS h3
    exact ⟨(J, T1, I, b, J'), x0, ζ, h⟩
  haveI : Nonempty (Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n) ×
      Finset (Fin n)) := ⟨(∅, ∅, ∅, id, ∅)⟩
  obtain ⟨⟨J, T1, I, b, J'⟩, h_step_39440⟩ := aux_lem_2589 h2f aux_sym_398
  obtain ⟨xz, hxz⟩ := eventually_exists_lem_2 (β := (Fin n → ℂ) × (Fin n → auxDef_1609 → ℂ))
    (Q := fun m p => aux_sym_3755 K0 T aux_sym_1951 a aux_sym_4881 (x m) J T1 I b J' p.1 p.2)
    (h_step_39440.mono fun m ⟨x0, ζ, h⟩ => ⟨(x0, ζ), h⟩)
  let x0 : ℕ → Fin n → ℂ := fun m => (xz m).1
  let ζ : ℕ → Fin n → auxDef_1609 → ℂ := fun m => (xz m).2
  have hP : ∀ᶠ m in hyp, aux_sym_3755 K0 T aux_sym_1951 a aux_sym_4881 (x m) J T1 I b J' (x0 m) (ζ m) := hxz
  obtain ⟨m0, hm0⟩ := hP.exists
  obtain ⟨-, h_step_15187, h_step_8570, h_step_11975, hcard, aux_sym_4348, -, -, -, -, -, -, h_step_36138, -, -, -, -, h_step_54700⟩ := hm0
  have h_step_17523 : ∀ i, i ∉ J → b i ∈ T1 := fun i hi => (aux_sym_4348 i hi).1
  have h_step_55648 : ∀ i ∈ J, i ∈ J' := fun i hi => (h_step_54700 i).2 (Or.inl hi)
  have hIJ' : ∀ i ∈ I, i ∉ J' := by
    intro i hi aux_sym_5952
    rcases (h_step_54700 i).1 aux_sym_5952 with h | h
    · exact Finset.disjoint_left.1 h_step_15187 (h_step_8570 hi) h
    · obtain ⟨s, s', hss⟩ := h_step_36138 i hi
      exact hss (h s s')
  have h_step_6322 : ∀ i, i ∉ J → ∀ᶠ m in hyp, ζ m i ∈ aux_sym_10665 ∧ ζ m (b i) ∈ aux_sym_10665 ∧
      (∀ s, 0 < (ζ m i s).im) ∧ (∀ s, 0 < (ζ m (b i) s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧ ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) =
        ζ m (b i) s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)) := by
    intro i hi
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, h_step_30172, -, -, -, hA, hIm, -, -, -, h_step_17912, -, -, -⟩ := hm
    obtain ⟨-, N, hN⟩ := h_step_30172 i hi
    exact ⟨hA i, hA (b i), hIm i, hIm (b i), matrix_det_lt_lem_2 h_step_13057 aux_sym_1422.J.aux_lem_10723 (hA i) (hA (b i))
      (hIm i) (hIm (b i)) N (h_step_17912 N i (b i) hN)⟩
  have h_step_25966 : ∀ i, i ∉ J → (i ∈ J' ↔ b i ∈ J') := by
    intro i hi
    obtain ⟨m, hm, hmb⟩ := (hP.and (h_step_6322 i hi)).exists
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJ'⟩ := hm
    obtain ⟨-, -, h_step_21633, h_step_21418, g, aux_sym_6395, hrel⟩ := hmb
    have aux_sym_6026 : b i ∉ J := Finset.disjoint_left.1 h_step_15187 (h_step_17523 i hi)
    rw [hJ', hJ']
    simp only [hi, aux_sym_6026, false_or]
    exact iff_of_matrix_det_lem h_step_21633 h_step_21418 g aux_sym_6395 hrel
  obtain ⟨i0, aux_sym_8999⟩ := h_step_11975
  let U : Finset (Fin n) := J'ᶜ
  have hU : ∀ i, i ∈ U ↔ i ∉ J' := fun i => Finset.mem_compl
  have hUne : U.Nonempty := ⟨i0, (hU i0).2 (hIJ' i0 aux_sym_8999)⟩
  have hgU : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ aux_sym_10665 ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s' := by
    refine hP.mono fun m hm i hi => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, -, -, -, -, -, -, hJ'⟩ := hm
    refine ⟨hA i, hIm i, ?_⟩
    by_contra hc
    push Not at hc
    exact (hU i).1 hi ((hJ' i).2 (Or.inr hc))
  rcases aux_sym_10524 h_step_38720 h2b h_step_53852 h_step_1831 h2f h_step_16821 h4 aux_sym_9572 U hUne ζ hgU with h1 | ⟨i, -, k, -, hik, N, hN⟩
  swap
  · exfalso
    obtain ⟨m, ⟨hm, h_step_10881⟩, hnot⟩ := ((hP.and hN).and (hx.2 N i k (Or.inl hik))).exists
    obtain ⟨-, -, -, -, -, -, -, -, h5, -, -, -, -, -, -, h_step_14939, -, -⟩ := hm
    exact hnot (h5 N i k (h_step_14939 N i k h_step_10881))

  let B : Finset (Fin n) := insert i0 (T1 \ (J' ∪ I))
  have h_step_30247 : ∀ i ∈ T1, i ∉ J' →
      aux_sym_2350 ζ i ∈ IntermediateField.adjoin (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2350 ζ '' ↑B) := by
    intro i hi h_step_27966
    by_cases h_step_50391 : i ∈ I
    · refine complex_of_eventually_lem ζ i i0 (hP.mono fun m hm => ?_) _
        (IntermediateField.subset_adjoin _ _ ⟨i0, Finset.mem_insert_self _ _, rfl⟩)
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, -, -, -, hdiff, -, -, -, -⟩ := hm
      exact ⟨hA i, hA i0, hdiff i h_step_50391 i0 aux_sym_8999⟩
    · exact IntermediateField.subset_adjoin _ _
        ⟨i, Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hi, by simp [h_step_27966, h_step_50391]⟩), rfl⟩
  have h_step_12919 : ∀ i ∈ U, aux_sym_2350 ζ i ∈ IntermediateField.adjoin (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2350 ζ '' ↑B) := by
    intro i hiU
    have h_step_27966 := (hU i).1 hiU
    by_cases h_step_53039 : i ∈ T1
    · exact h_step_30247 i h_step_53039 h_step_27966
    · have h_step_1603 : i ∉ J := fun h => h_step_27966 (h_step_55648 i h)
      have hk := h_step_30247 (b i) (h_step_17523 i h_step_1603) (fun h => h_step_27966 ((h_step_25966 i h_step_1603).2 h))
      exact complex_of_matrix_det_lem_4 ζ i (b i) ((h_step_6322 i h_step_1603).mono fun m hm =>
        ⟨hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2⟩) _ hk
  have h_step_8049 : aux_sym_2662.aux_sym_332 (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_7642 ζ '' ↑U) ≤ B.card := by
    refine (le_of_intermediate_field_lem_7 (aux_sym_7642 ζ '' ↑U) (aux_sym_2350 ζ '' ↑B) ?_).trans
      ((Set.encard_image_le (aux_sym_2350 ζ) (↑B : Set (Fin n))).trans
        (Set.encard_coe_eq_coe_finsetCard B).le)
    rintro y ⟨i, hi, rfl⟩
    rw [alg_hom_complex_eq_of_eventually_lem ζ i (hP.mono fun m hm => hm.2.2.2.2.2.2.2.2.2.1 i)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (h_step_12919 i hi)
  have h_step_54353 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (complexFilterDef_2 x) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (aux_sym_2662.Z.aux_sym_348 ℂ) = ringHomComplexFilterDef.comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show complexFilterDef_2 x = fun j => ((fun m => x m j : ℕ → ℂ) : aux_sym_2662.Z.aux_sym_348 ℂ) from rfl,
      mvpoly_eval_lem_11 _ (RingHom.id ℂ) ringHomComplexFilterDef (fun _ => rfl) x, eventually_iff_lem_4]
    simp only [MvPolynomial.eval₂_map, RingHom.id_comp, MvPolynomial.aeval_def]
  have h_step_33655 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (aux_sym_2423 ζ) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x0 m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (aux_sym_2662.Z.aux_sym_348 aux_sym_67) =
        ((ringHomFilterDef (algebraMap ℂ aux_sym_67)).comp ringHomComplexFilterDef).comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show aux_sym_2423 ζ = fun i =>
        ((fun m => toM (fun s => aux_sym_2662.aux_sym_5590 (ζ m i s)) : ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67) from rfl,
      mvpoly_eval_lem_11 _ (algebraMap ℂ aux_sym_67) ((ringHomFilterDef (algebraMap ℂ aux_sym_67)).comp ringHomComplexFilterDef) (fun _ => rfl),
      eventually_iff_lem_4]
    constructor
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, h_step_1237⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, h_step_50387, -, -, -, -, -, -⟩ := h_step_1237
      exact (h_step_50387 G).1 ((mvpoly_alg_hom_iff_of_intermediate_field_lem h4 (ζ m) hA hIm G).1 hm)
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, h_step_1237⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, h_step_50387, -, -, -, -, -, -⟩ := h_step_1237
      exact (mvpoly_alg_hom_iff_of_intermediate_field_lem h4 (ζ m) hA hIm G).2 ((h_step_50387 G).2 hm)
  have aux_sym_8526 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (aux_sym_2423 ζ) G = 0 ↔
      MvPolynomial.aeval (complexFilterDef_2 x) G = 0 := by
    intro G
    rw [h_step_33655, h_step_54353]
    constructor
    · intro h
      exact (h.and hP).mono fun m hm => hm.2.2.2.2.2.2.2.1 G hm.1
    · intro h
      have hG : G ∈ Ideal.span (aux_sym_4881 : Set (MvPolynomial (Fin n) K0)) := (h_step_22058 G).1 h
      exact hP.mono fun m hm => mvpoly_aeval_eq_zero_of_intermediate_field_lem_4 aux_sym_4881 (x0 m) hm.2.2.2.2.2.2.2.1 G hG
  have h_step_33262 := aux_sym_2662.S.IntermediateFieldMvpolyNs13.aux_lem_26782 K0 (aux_sym_2662.Z.aux_sym_348 aux_sym_67) (aux_sym_2662.Z.aux_sym_348 ℂ) (Fin n) (aux_sym_2423 ζ) (complexFilterDef_2 x) aux_sym_8526
  have hB : aux_sym_2423 ζ '' ↑J' ⊆ Set.range (algebraMap (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2662.Z.aux_sym_348 aux_sym_67)) := by
    rintro y ⟨i, hi, rfl⟩
    refine ⟨((fun m => aux_sym_2662.aux_sym_5590 (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) : ℕ → ℂ) : aux_sym_2662.Z.aux_sym_348 ℂ), ?_⟩
    show ((fun m => algebraMap ℂ aux_sym_67 (aux_sym_2662.aux_sym_5590 (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩)) :
      ℕ → aux_sym_67) : aux_sym_2662.Z.aux_sym_348 aux_sym_67) = aux_sym_2423 ζ i
    rw [aux_sym_2423, Filter.Germ.coe_eq]
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJx, hJ'⟩ := hm
    have hconst : (fun s => aux_sym_2662.aux_sym_5590 (ζ m i s)) =
        fun _ => aux_sym_2662.aux_sym_5590 (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) := by
      funext s
      rcases (hJ' i).1 hi with aux_sym_5952 | hc
      · rw [hJx i aux_sym_5952 s, hJx i aux_sym_5952]
      · rw [hc s]
    show algebraMap ℂ aux_sym_67 _ = toM _
    rw [hconst, alg_hom_complex_eq_lem_4]
  have hunion : aux_sym_2423 ζ '' ↑U ∪ aux_sym_2423 ζ '' ↑J' = aux_sym_2423 ζ '' Set.univ := by
    rw [← Set.image_union]
    congr 1
    ext i
    by_cases h : i ∈ J' <;> simp [U]
  have h_step_9365 := le_of_alg_hom_lem_12 (K := K0) (C := aux_sym_2662.Z.aux_sym_348 ℂ) (F := aux_sym_2662.Z.aux_sym_348 aux_sym_67) (aux_sym_2423 ζ '' ↑U) (aux_sym_2423 ζ '' ↑J') hB
  rw [hunion] at h_step_9365

  let e := J'.orderEmbOfFin rfl
  let x' : ℕ → Fin J'.card → ℂ := fun m i => x m (e i)
  have hlt : J'.card < n := by
    have h1 : J' ≠ Finset.univ := fun h => hIJ' i0 aux_sym_8999 (h ▸ Finset.mem_univ i0)
    simpa using (Finset.card_lt_iff_ne_univ J').2 h1
  have hpre : ∀ j ∈ J', ∃ j' : Fin J'.card, e j' = j := fun j hj => by
    have h1 : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hj
    exact h1
  have h_step_34840 : intermediateFieldComplexEventuallyDef_2 K0 x' (((J \ aux_sym_1951).image a).card + (T1 ∩ J').card) 0 := by
    unfold intermediateFieldComplexEventuallyDef_2
    refine ⟨hP.mono fun m hm => ⟨?_, by simp⟩, fun N i' k' h => hx.2 N (e i') (e k') ?_⟩
    · obtain ⟨hS, -, -, -, -, h_step_30172, -, -, h5, -, -, -, -, -, -, -, -, -⟩ := hm
      let aux_sym_3548 : Finset (Fin n) := ((J \ aux_sym_1951).image a).image
        (fun k => if h : ∃ i ∈ J \ aux_sym_1951, a i = k then h.choose else k) ∪ (T1 ∩ J')
      show ∃ T'' : Finset (Fin J'.card), T''.card ≤ _ ∧ ∀ i, _
      refine ⟨Finset.univ.filter (fun i' => e i' ∈ aux_sym_3548), ?_, fun i' => ?_⟩
      · calc (Finset.univ.filter (fun i' => e i' ∈ aux_sym_3548)).card ≤ aux_sym_3548.card :=
              Finset.card_le_card_of_injOn e (by intro i' hi'; exact (Finset.mem_filter.1 hi').2)
                e.injective.injOn
          _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
      · have h_step_27966 : e i' ∈ J' := Finset.orderEmbOfFin_mem J' rfl i'
        by_cases h_step_1603 : e i' ∈ J
        · by_cases aux_sym_2572 : e i' ∈ aux_sym_1951
          · left
            exact ⟨x m (e i'), (hS.1 (e i')).1 aux_sym_2572, fun y hy => by
              rw [Set.mem_singleton_iff] at hy
              subst hy
              rfl⟩
          · right
            have hex : ∃ i ∈ J \ aux_sym_1951, a i = a (e i') := ⟨e i', Finset.mem_sdiff.2 ⟨h_step_1603, aux_sym_2572⟩, rfl⟩
            obtain ⟨hc1, aux_sym_514⟩ := hex.choose_spec
            obtain ⟨j'', h_step_6263⟩ := hpre _ (h_step_55648 _ (Finset.mem_sdiff.1 hc1).1)
            refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [h_step_6263]
              apply Finset.mem_union_left
              rw [Finset.mem_image]
              exact ⟨a (e i'), Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨h_step_1603, aux_sym_2572⟩), dif_pos hex⟩
            · obtain ⟨-, -, aux_sym_10678, hN1⟩ := hS.2.2.2 (e i') aux_sym_2572
              obtain ⟨-, -, N2, hN2⟩ := hS.2.2.2 _ (Finset.mem_sdiff.1 hc1).2
              rw [aux_sym_514] at hN2
              obtain ⟨K, hK⟩ := aux_sym_1422.J.aux_lem_16885 N2 aux_sym_10678 _ _ _ (aux_sym_1422.J.aux_lem_25185 _ _ _ hN2) hN1
              refine ⟨K, fun y hy => ?_⟩
              rw [Set.mem_singleton_iff] at hy
              subst hy
              show complexDef_349 K (x m (e j'')) (x m (e i'))
              rw [h_step_6263]
              exact hK
        · right
          have aux_sym_6026 := (h_step_25966 (e i') h_step_1603).1 h_step_27966
          obtain ⟨j'', h_step_6263⟩ := hpre _ aux_sym_6026
          refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [h_step_6263]
            exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨h_step_17523 _ h_step_1603, aux_sym_6026⟩)
          · obtain ⟨-, N, hN⟩ := h_step_30172 (e i') h_step_1603
            refine ⟨N, fun y hy => ?_⟩
            rw [Set.mem_singleton_iff] at hy
            subst hy
            show complexDef_349 N (x m (e j'')) (x m (e i'))
            rw [h_step_6263]
            exact aux_sym_1422.J.aux_lem_25185 _ _ _ (h5 N _ _ hN)
    · rcases h with h | h
      · exact Or.inl (e.injective.ne h)
      · exact Or.inr h
  have h_step_53495 := h_step_20283 J'.card hlt K0 hK0 x' _ 0 h_step_34840
  have hrange : Set.range (complexFilterDef_2 x') = complexFilterDef_2 x '' ↑J' := by
    rw [show complexFilterDef_2 x' = complexFilterDef_2 x ∘ e from rfl, Set.range_comp, Finset.range_orderEmbOfFin]
  have hv' : intermediateFieldAlgHomComplexDef_4 K0 (Set.range (complexFilterDef_2 x')) = aux_sym_2662.aux_sym_332 K0 (aux_sym_2423 ζ '' ↑J') := by
    rw [hrange, h_step_33262]
    rfl
  have aux_sym_6589 : intermediateFieldAlgHomComplexDef_4 K0 (Set.range (complexFilterDef_2 x)) = aux_sym_2662.aux_sym_332 K0 (aux_sym_2423 ζ '' Set.univ) := by
    rw [← Set.image_univ, h_step_33262]
    rfl
  rw [aux_sym_6589]
  rw [hv'] at h_step_53495
  have h_step_40752 : aux_sym_2662.aux_sym_332 (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2423 ζ '' ↑U) ≤ U.card := card_le_of_finset_lem_81 _ _
  have h_step_33477 : aux_sym_2662.aux_sym_332 K0 (aux_sym_2423 ζ '' ↑J') ≤ J'.card := card_le_of_finset_lem_81 _ _
  have h_step_35208 : aux_sym_2662.aux_sym_332 K0 (aux_sym_2423 ζ '' Set.univ) ≤ n := by
    rw [← Finset.coe_univ]
    exact (card_le_of_finset_lem_81 _ _).trans (by simp)
  have hUc : U.card = n - J'.card := by simp [U, Finset.card_compl]
  have h_step_45966 : J'.card ≤ n := by simpa using Finset.card_le_univ J'
  have hBc : B.card ≤ (T1 \ (J' ∪ I)).card + 1 := Finset.card_insert_le _ _
  have hsplit : (T1 \ (J' ∪ I)).card + (T1 ∩ (J' ∪ I)).card = T1.card :=
    Finset.card_sdiff_add_card_inter _ _
  have hdisj : Disjoint (T1 ∩ J') I :=
    Finset.disjoint_left.2 (fun i hi h_step_50391 => hIJ' i h_step_50391 (Finset.mem_inter.1 hi).2)
  have hsub : (T1 ∩ J') ∪ I ⊆ T1 ∩ (J' ∪ I) := by
    intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h).1,
        Finset.mem_union_left _ (Finset.mem_inter.1 h).2⟩
    · exact Finset.mem_inter.2 ⟨h_step_8570 h, Finset.mem_union_right _ h⟩
  have h_step_41949 : (T1 ∩ J').card + I.card ≤ (T1 ∩ (J' ∪ I)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  generalize aux_sym_2662.aux_sym_332 (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_7642 ζ '' ↑U) = aux_sym_7674 at h1 h_step_8049
  generalize aux_sym_2662.aux_sym_332 (aux_sym_2662.Z.aux_sym_348 ℂ) (aux_sym_2423 ζ '' ↑U) = yR at h1 h_step_9365 h_step_40752
  generalize aux_sym_2662.aux_sym_332 K0 (aux_sym_2423 ζ '' ↑J') = h_step_6380 at h_step_9365 h_step_53495 h_step_33477
  generalize aux_sym_2662.aux_sym_332 K0 (aux_sym_2423 ζ '' Set.univ) = aux_sym_10081 at h_step_9365 h_step_35208 ⊢
  lift aux_sym_7674 to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_step_8049
  lift yR to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_step_40752
  lift h_step_6380 to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_step_33477
  lift aux_sym_10081 to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_step_35208
  norm_cast at h1 h_step_8049 h_step_9365 h_step_53495 ⊢
  omega

end

end aux_sym_2662.Z.IntermediateFieldDerivationNs19
