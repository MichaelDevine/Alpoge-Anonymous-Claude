import Mathlib
import Proofs.Finrank.FinrankComplexDerivDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K

open Metric Set Module

noncomputable section

namespace aux_sym_2033

section basic
variable {X : Type} {C : AuxStruct76 X}

theorem aux_sym_2745 (d : ℕ) (c : ℝ) : aux_sym_7951 C d (fun _ => c) := (aux_sym_7951.const c).mono (Nat.zero_le d)

theorem aux_decl_23 {d : ℕ} {f g : X → ℝ} (h : ∀ x, g x = f x) (hf : aux_sym_7951 C d f) : aux_sym_7951 C d g :=
  hf.congr (fun x _ => h x)

theorem aux_sym_828 {d : ℕ} {f : X → ℝ} (c : ℝ) (hf : aux_sym_7951 C d f) : aux_sym_7951 C d (fun x => c * f x) :=
  ((aux_sym_7951.const c).mul hf).mono (by omega)

theorem aux_sym_60 {d : ℕ} {f g : X → ℝ} (hf : aux_sym_7951 C d f) (hg : aux_sym_7951 C d g) : aux_sym_7951 C d (fun x => f x - g x) :=
  aux_decl_23 (fun x => by ring) (hf.add (aux_sym_828 (-1) hg))

theorem aux_lem_32826 {d : ℕ} {f : X → ℂ} :
    normDef_36 C d f ↔ aux_sym_7951 C d (fun x => (f x).re) ∧ aux_sym_7951 C d (fun x => (f x).im) := by
  refine ⟨fun h => ⟨h Complex.reCLM, h Complex.imCLM⟩, fun h l => ?_⟩
  refine aux_decl_23 (fun x => ?_) ((aux_sym_828 (l 1) h.1).add (aux_sym_828 (l Complex.I) h.2))
  have e : f x = (f x).re • (1 : ℂ) + (f x).im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem aux_decl_219 {d e : ℕ} {f g : X → ℂ} (hf : normDef_36 C d f) (hg : normDef_36 C e g) :
    normDef_36 C (d + e) (fun x => f x * g x) := by
  rw [aux_lem_32826] at *
  exact ⟨aux_decl_23 (fun x => Complex.mul_re _ _) (aux_sym_60 (hf.1.mul hg.1) (hf.2.mul hg.2)),
    aux_decl_23 (fun x => Complex.mul_im _ _) ((hf.1.mul hg.2).add (hf.2.mul hg.1))⟩

theorem of_complex_lem_337 (d : ℕ) (c : ℂ) : normDef_36 C d (fun _ => c) := fun l => aux_sym_2745 d (l c)

theorem of_complex_lem_959 {d : ℕ} {f g : X → ℂ} (hf : normDef_36 C d f) (hg : normDef_36 C d g) :
    normDef_36 C d (fun x => f x - g x) := fun l => aux_decl_23 (fun x => by simp) (aux_sym_60 (hf l) (hg l))

theorem of_complex_lem_31 {d e : ℕ} {f : X → ℂ} (h : d ≤ e) (hf : normDef_36 C d f) : normDef_36 C e f :=
  fun l => (hf l).mono h

theorem of_complex_lem_446 {d : ℕ} {f g : X → ℂ} (h : ∀ x, g x = f x) (hf : normDef_36 C d f) : normDef_36 C d g :=
  fun l => aux_decl_23 (fun x => by rw [h x]) (hf l)

theorem up {D : AuxStruct76 X} (hU : D.U ⊆ C.U) (hG : C.G ⊆ D.G) {d : ℕ} {f : X → ℝ} (hf : aux_sym_7951 C d f) :
    aux_sym_7951 D d f := by
  induction hf with
  | const c => exact aux_sym_7951.const c
  | gen hg => exact aux_sym_7951.gen (hG hg)
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono h _ ih => exact ih.mono h
  | congr h _ ih => exact ih.congr fun x hx => h x (hU hx)

theorem complex_lem_289 {f : X → ℂ} (h1 : (fun x => (f x).re) ∈ C.G) (h2 : (fun x => (f x).im) ∈ C.G) :
    normDef_36 (C.ext ℂ) 1 (fun p => f p.1) :=
  aux_lem_32826.2 ⟨aux_sym_7951.gen (Or.inl ⟨_, h1, rfl⟩), aux_sym_7951.gen (Or.inl ⟨_, h2, rfl⟩)⟩

theorem complex_lem_108 : normDef_36 (C.ext ℂ) 1 (fun p => p.2) := fun l => aux_sym_7951.gen (Or.inr ⟨l, rfl⟩)

end basic

theorem aux_sym_8919 {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).re) (Complex.reCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.reCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem aux_sym_6739 {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).im) (Complex.imCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.imCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem aux_sym_2410 {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).re) z e = (f' * e).re := by
  rw [(aux_sym_8919 h).fderiv]; rfl

theorem deriv_eq_of_complex_lem_25 {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).im) z e = (f' * e).im := by
  rw [(aux_sym_6739 h).fderiv]; rfl

theorem norm_eq_lem_34 : ‖complexDef_343‖ = 2 * Real.pi := by
  simp [complexDef_343, abs_of_pos Real.pi_pos]

theorem norm_le_lem_85 : 6 ≤ ‖complexDef_343‖ := by rw [norm_eq_lem_34]; linarith [Real.pi_gt_three]

theorem norm_le_lem_99 : ‖complexDef_343‖ ≤ 7 := by rw [norm_eq_lem_34]; linarith [Real.pi_lt_d2]

theorem aux_ne_zero_lem_874 : complexDef_343 ≠ 0 := norm_pos_iff.1 (by linarith [norm_le_lem_85])

theorem of_complex_deriv_lem_14 {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 f U := (hf.contDiffOn hU).restrict_scalars ℝ

theorem aux_sym_3094 {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).re) U := Complex.reCLM.contDiff.comp_contDiffOn (of_complex_deriv_lem_14 hU hf)

theorem aux_sym_6749 {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).im) U := Complex.imCLM.contDiff.comp_contDiffOn (of_complex_deriv_lem_14 hU hf)

theorem deriv_of_complex_lem_47 {D : AuxStruct76 ℂ} {α : ℕ} {f F : ℂ → ℂ}
    (hs : ∀ z ∈ D.U, aux_sym_8567 z ≠ 0 ∧ HasDerivAt f (complexDef_343 * aux_sym_8567 z * F z) z) (hF : normDef_36 D α F) (e : ℂ) :
    aux_sym_7951 D α (fun z => fderiv ℝ (fun w => (f w).re) z (complexDef_610 z e)) ∧
      aux_sym_7951 D α (fun z => fderiv ℝ (fun w => (f w).im) z (complexDef_610 z e)) := by
  have h := aux_lem_32826.1 (aux_decl_219 hF (of_complex_lem_337 0 e))
  have k : ∀ z ∈ D.U, complexDef_343 * aux_sym_8567 z * F z * complexDef_610 z e = F z * e := by
    intro z hz
    have := (hs z hz).1
    have := aux_ne_zero_lem_874
    simp only [complexDef_610, ContinuousLinearMap.mul_apply']
    field_simp
  exact ⟨h.1.congr fun z hz => by rw [aux_sym_2410 (hs z hz).2, k z hz],
    h.2.congr fun z hz => by rw [deriv_eq_of_complex_lem_25 (hs z hz).2, k z hz]⟩

def complexDef_454 (U : Set ℂ) : AuxStruct76 ℂ :=
  ⟨U, {fun z => (aux_sym_8244 z).re, fun z => (aux_sym_8244 z).im, fun z => (aux_decl_48 z).re, fun z => (aux_decl_48 z).im}⟩

structure AuxStruct28 (D : AuxStruct76 ℂ) (n : ℕ) : Prop where
  sub : D.U ⊆ aux_sym_1422.AuxNs14
  smooth : auxDef_101 D
  base : Base D n
  fr : ∀ g ∈ D.G, ∀ e, aux_sym_7951 D 3 (fun z => fderiv ℝ g z (complexDef_610 z e))
  gen : (complexDef_454 D.U).G ⊆ D.G

theorem aux_decl_287 (U : Set ℂ) : normDef_36 (complexDef_454 U) 1 aux_decl_48 :=
  aux_lem_32826.2 ⟨aux_sym_7951.gen (by simp [complexDef_454]), aux_sym_7951.gen (by simp [complexDef_454])⟩

theorem aux_sym_838 (U : Set ℂ) : normDef_36 (complexDef_454 U) 1 aux_sym_8244 :=
  aux_lem_32826.2 ⟨aux_sym_7951.gen (by simp [complexDef_454]), aux_sym_7951.gen (by simp [complexDef_454])⟩

theorem of_complex_lem_182 (h0 : aux_sym_9461) (hd : complexDerivNormDef_4) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ aux_sym_1422.AuxNs14)
    (h : (InjOn aux_decl_48 U ∧ ∀ z ∈ U, aux_sym_8244 z ≠ 0) ∨ (InjOn aux_sym_8244 U ∧ ∀ z ∈ U, aux_decl_48 z ≠ 0)) : AuxStruct28 (complexDef_454 U) 5 := by
  have s0 : ∀ z ∈ U, aux_sym_8567 z ≠ 0 := fun z hz => (h0.1 z (hs hz)).1
  have aux_sym_7068 : ∀ z ∈ U, aux_decl_48 z ^ 3 - aux_sym_8244 z ^ 2 = 1728 := fun z hz => (h0.1 z (hs hz)).2.2.1
  have e2 : ∀ z ∈ U, HasDerivAt aux_decl_48 (complexDef_343 * aux_sym_8567 z * (-aux_sym_8244 z / 3)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.1
  have aux_sym_7858 : ∀ z ∈ U, HasDerivAt aux_sym_8244 (complexDef_343 * aux_sym_8567 z * (-aux_decl_48 z ^ 2 / 2)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.2.1
  have d2 : DifferentiableOn ℂ aux_decl_48 U := fun z hz => (e2 z hz).differentiableAt.differentiableWithinAt
  have d3 : DifferentiableOn ℂ aux_sym_8244 U := fun z hz => (aux_sym_7858 z hz).differentiableAt.differentiableWithinAt
  have aux_sym_5630 := aux_ne_zero_lem_874
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, subset_rfl⟩
  · rintro g (rfl | rfl | rfl | rfl)
    exacts [aux_sym_3094 hU d3, aux_sym_6749 hU d3, aux_sym_3094 hU d2, aux_sym_6749 hU d2]
  · rcases h with ⟨hi, hn⟩ | ⟨hi, hn⟩
    · have aux_sym_3389 := hd.2.1 U aux_decl_48 hU d2 hi fun z hz => by
        rw [(e2 z hz).deriv]; simp [aux_sym_5630, s0 z hz, hn z hz]
      have aux_sym_10448 : auxDef_101 (⟨U, {fun z => (aux_decl_48 z).re, fun z => (aux_decl_48 z).im}⟩ : AuxStruct76 ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [aux_sym_3094 hU d2, aux_sym_6749 hU d2]⟩
      have x1 := complex_lem_289 (C := ⟨U, {fun z => (aux_decl_48 z).re, fun z => (aux_decl_48 z).im}⟩) (f := aux_decl_48) (by simp) (by simp)
      exact (hd.2.2 _ 0 3 aux_sym_10448 aux_sym_3389).2.1 aux_sym_8244 (fun p => aux_decl_48 p.1 * aux_decl_48 p.1 * aux_decl_48 p.1 - p.2 * p.2 - 1728) (of_complex_deriv_lem_14 hU d3)
        (of_complex_lem_959 (of_complex_lem_959 (aux_decl_219 (aux_decl_219 x1 x1) x1) (of_complex_lem_31 (by norm_num) (aux_decl_219 complex_lem_108 complex_lem_108))) (of_complex_lem_337 3 _))
        fun z hz => ⟨by linear_combination aux_sym_7068 z hz, -(1 * aux_sym_8244 z + aux_sym_8244 z * 1),
          by simpa [← two_mul] using hn z hz,
          (((hasDerivAt_id' (aux_sym_8244 z)).fun_mul (hasDerivAt_id' (aux_sym_8244 z))).const_sub
            (aux_decl_48 z * aux_decl_48 z * aux_decl_48 z)).sub_const 1728⟩
    · have aux_sym_3389 := hd.2.1 U aux_sym_8244 hU d3 hi fun z hz => by
        rw [(aux_sym_7858 z hz).deriv]; simp [aux_sym_5630, s0 z hz, hn z hz]
      have aux_sym_10448 : auxDef_101 (⟨U, {fun z => (aux_sym_8244 z).re, fun z => (aux_sym_8244 z).im}⟩ : AuxStruct76 ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [aux_sym_3094 hU d3, aux_sym_6749 hU d3]⟩
      have x1 := complex_lem_289 (C := ⟨U, {fun z => (aux_sym_8244 z).re, fun z => (aux_sym_8244 z).im}⟩) (f := aux_sym_8244) (by simp) (by simp)
      have aux_sym_8407 := (hd.2.2 _ 0 3 aux_sym_10448 aux_sym_3389).2.1 aux_decl_48 (fun p => p.2 ^ 3 - aux_sym_8244 p.1 * aux_sym_8244 p.1 - 1728) (of_complex_deriv_lem_14 hU d2)
        (of_complex_lem_959 (of_complex_lem_959 (of_complex_lem_446 (fun p => by ring) (aux_decl_219 (aux_decl_219 complex_lem_108 complex_lem_108) complex_lem_108))
          (of_complex_lem_31 (by norm_num) (aux_decl_219 x1 x1))) (of_complex_lem_337 3 _))
        fun z hz => ⟨by linear_combination aux_sym_7068 z hz, ((3 : ℕ) : ℂ) * aux_decl_48 z ^ (3 - 1),
          by simpa using hn z hz, ((hasDerivAt_pow 3 (aux_decl_48 z)).sub_const (aux_sym_8244 z * aux_sym_8244 z)).sub_const 1728⟩
      have : complexDef_454 U = (⟨U, {fun z => (aux_sym_8244 z).re, fun z => (aux_sym_8244 z).im}⟩ : AuxStruct76 ℂ).aux_decl_76 aux_decl_48 := by
        simp only [complexDef_454, AuxStruct76.aux_decl_76]
        congr 1
        ext g
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto
      rw [this]
      exact aux_sym_8407
  · have a2 := deriv_of_complex_lem_47 (D := complexDef_454 U) (α := 3) (fun z hz => ⟨s0 z hz, e2 z hz⟩)
      (of_complex_lem_446 (fun z => by ring) (of_complex_lem_31 (by norm_num) (aux_decl_219 (aux_sym_838 U) (of_complex_lem_337 0 (-1 / 3)))))
    have a3 := deriv_of_complex_lem_47 (D := complexDef_454 U) (α := 3) (fun z hz => ⟨s0 z hz, aux_sym_7858 z hz⟩)
      (of_complex_lem_446 (fun z => by ring) (of_complex_lem_31 (by norm_num) (aux_decl_219 (aux_decl_219 (aux_decl_287 U) (aux_decl_287 U)) (of_complex_lem_337 0 (-1 / 2)))))
    rintro g (rfl | rfl | rfl | rfl) e
    exacts [(a3 e).1, (a3 e).2, (a2 e).1, (a2 e).2]

end aux_sym_2033

end

end AuxNs1566.K
