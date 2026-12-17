import Proofs.Derivation.DerivationSubalgebraComplex
import Proofs.Galois.GaloisMvpolyRingHom2

noncomputable section

open Metric Set

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_279
open AuxNs5459 (aux_sym_1914)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

section Algebra
variable {y : Fin d → K} (A : AuxStruct20 k y n) {R : Subalgebra k K}

private lemma aux_mem_lem_2301 (b : Fin A.N) (i : Fin A.M) : A.w i / A.σ b ∈ A.ring b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private lemma aux_lem_21301 (hR : A.AuxNs1035 R) (b : Fin A.N) : A.ring b ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simpa only [div_eq_mul_inv, SetLike.mem_coe] using R.mul_mem (hR.1 i) (hR.2.2 b).1

private lemma aux_lt_lem_1076 {c : ℕ} (hc : A.auxDef_9412 c) : 0 < A.N := by
  obtain ⟨b, -⟩ := hc.1 ⊤ fun _ => trivial
  exact Fin.pos b

end Algebra

variable [Algebra k ℂ]

section Values
variable {R : Subalgebra k K}

private lemma aux_sym_6400 {s : K} (hs : s ∈ R) (φ : aux_sym_7939 R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp only [aux_sym_7939.val, hs, dite_true]

private lemma aux_lem_319 (φ : aux_sym_7939 R) : φ.val (1 : K) = 1 := by
  rw [aux_sym_6400 R.one_mem]; exact map_one (show R →ₐ[k] ℂ from φ)

private lemma aux_lem_585 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : aux_sym_7939 R) : φ.val (s * t) = φ.val s * φ.val t := by
  rw [aux_sym_6400 (R.mul_mem hs ht), aux_sym_6400 hs, aux_sym_6400 ht]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma aux_lem_531 {s : K} (hs : s ∈ R) (m : ℕ) (φ : aux_sym_7939 R) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [aux_sym_6400 (R.pow_mem hs m), aux_sym_6400 hs]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ m

private lemma aux_lem_253 {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) (φ : aux_sym_7939 R) : φ.val s ≠ 0 := by
  intro h
  have := aux_lem_585 hs hs' φ
  rw [mul_inv_cancel₀ h0, aux_lem_319, h, zero_mul] at this
  exact one_ne_zero this

private lemma aux_sym_380 (s : K) : Continuous fun φ : aux_sym_7939 R => φ.val s := by
  have : Continuous fun φ : aux_sym_7939 R => fun s : K => φ.val s := continuous_induced_dom
  exact (continuous_apply s).comp this

end Values

section subalgebra_aux
variable {y : Fin d → K} (A : AuxStruct20 k y n) {R : Subalgebra k K} {U : aux_sym_2191 (aux_sym_7939 R) n}

private lemma norm_le_lem_84 {b : Fin A.N} {T : AuxNs444 (aux_sym_7939 R) n} (hT : A.AuxNs2932 b T) {s : K} (hs : s ∈ A.ring b) :
    ∃ C : ℝ, ∀ ζ ∈ T.aux_sym_94, ‖(T.ι ζ).val s‖ ≤ C := by
  obtain ⟨Φ, hΦ, -, h_step_37673⟩ := hT.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall T.c (2 * T.r)).exists_bound_of_continuousOn
    ((aux_sym_380 (R := A.ring b) s).comp_continuousOn hΦ)
  exact ⟨C, fun ζ hζ => (h_step_37673 ζ hζ s hs).symm ▸ hC ζ (ball_subset_closedBall hζ.1)⟩

private lemma aux_eq_lem_1313 (φ : aux_sym_7939 R) : aux_sym_1914 (φ.aux_sym_317 (A.w ∘ A.o)) = 1 + aux_sym_1914 (φ.aux_sym_317 A.auxDef_261) := by
  simp only [aux_sym_1914, aux_sym_7939.aux_sym_317, Function.comp_apply, Fin.sum_univ_succ, A.one, aux_lem_319, norm_one, one_pow, AuxStruct20.auxDef_261]

private lemma norm_le_lem_153 (hR : A.AuxNs1035 R) (hB : AuxNs377 R) (b : Fin A.N) :
    ∃ B : ℝ, ∀ φ : aux_sym_7939 R, ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + aux_sym_1914 (φ.aux_sym_317 A.auxDef_261)) := by
  obtain ⟨B, hB⟩ := hB (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun _ => hR.1 _) (hR.1 _) (A.dom (A.s b)).1
  exact ⟨B, fun φ => (hB φ).trans_eq (by rw [aux_eq_lem_1313 A φ])⟩

private lemma aux_lem_7627 (hR : A.AuxNs1035 R) (hU : DerivationStruct U A.auxDef_261 A.D) {b : Fin A.N} {T : AuxNs444 (aux_sym_7939 R) n}
    (hT : A.AuxNs2932 b T) : T.AuxNs202 U.α (aux_sym_7939.val (A.σ b) ∘ T.ι) := by
  have h_step_16227 : A.σ b ∈ R := hR.1 (A.s b)
  have h_step_41279 : A.σ b ≠ 0 := A.ne b
  choose C hC using fun i : Fin (n + 1) => norm_le_lem_84 A hT (aux_mem_lem_2301 A b (A.o i))
  obtain ⟨B, hB⟩ := norm_le_lem_153 A hR hU.aux_sym_5639 b
  have hM : 0 < ∑ i, C i ^ 2 + 1 := by positivity
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have aux_sym_6589 : x.val (A.σ b) ≠ 0 := aux_lem_253 h_step_16227 (hR.2.2 b).1 h_step_41279 x
  have hs : 0 < ‖x.val (A.σ b)‖ ^ 2 := by positivity
  have ht : 0 < 1 + aux_sym_1914 (x.aux_sym_317 A.auxDef_261) := by unfold aux_sym_1914; positivity
  have aux_sym_10764 : 1 + aux_sym_1914 (x.aux_sym_317 A.auxDef_261) ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
    rw [← aux_eq_lem_1313 A x]
    calc ∑ i, ‖x.aux_sym_317 (A.w ∘ A.o) i‖ ^ 2 ≤ ∑ i, ‖x.val (A.σ b)‖ ^ 2 * C i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : x.aux_sym_317 (A.w ∘ A.o) i = x.val (A.σ b) * x.val (A.w (A.o i) / A.σ b) := by
            rw [← aux_lem_585 h_step_16227 (aux_lem_21301 A hR b (aux_mem_lem_2301 A b (A.o i))), mul_div_cancel₀ _ h_step_41279]; rfl
          rw [he, norm_mul, mul_pow]
          gcongr
          exact hC i ζ hζ
      _ ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_comm]; gcongr; linarith
  have h_step_7145 : ‖x.val (A.σ b)‖ ^ 2 ≤ max B 1 * (1 + aux_sym_1914 (x.aux_sym_317 A.auxDef_261)) :=
    (hB x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  have hα : U.α x = Real.log (1 + aux_sym_1914 (x.aux_sym_317 A.auxDef_261)) := by simp only [aux_sym_2191.α, hU.proj]
  refine ⟨aux_sym_6589, ?_⟩
  rw [Function.comp_apply, hα, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log ht aux_sym_10764
    rw [Real.log_mul hM.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]
  · have h := Real.log_le_log hs h_step_7145
    rw [Real.log_mul hB'.ne' ht.ne'] at h
    linarith [le_max_right (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]

private lemma complex_deriv_of_derivation_lem {ξ : Fin n → K} {D : Fin n → Derivation k K K} (hU : DerivationStruct U ξ D)
    {T : AuxNs444 (aux_sym_7939 R) n} (hon : T.AuxNs6217 U) {s : K} (hs : s ∈ R) :
    DifferentiableOn ℂ (aux_sym_7939.val s ∘ T.ι) T.aux_sym_94 :=
  (hon.1.2.2.2.1 _ (hU.aux_sym_11016 s hs)).1 T.aux_sym_94 T.ι hon.2.2

private lemma log_lem_42 (hR : A.AuxNs1035 R) {b : Fin A.N} {T : AuxNs444 (aux_sym_7939 R) n} (hT : A.AuxNs2932 b T)
    {r : ℕ} (w : Fin r → K) {s : K} (hs0 : s ≠ 0) (h_step_2664 : s ∈ R) (h_step_40678 : s⁻¹ ∈ R) (hw : ∀ j, w j / s ∈ A.ring b)
    {j : Fin r} (hj : s / w j ∈ A.ring b) (hj0 : w j ≠ 0) :
    T.AuxNs202 (fun φ => Real.log (aux_sym_1914 (φ.aux_sym_317 w))) (aux_sym_7939.val s ∘ T.ι) := by
  choose M hM using fun i => norm_le_lem_84 A hT (hw i)
  obtain ⟨M₀, h_step_7816⟩ := norm_le_lem_84 A hT hj
  have h_step_7802 : ∀ i, w i / s ∈ R := fun i => aux_lem_21301 A hR b (hw i)
  have h_step_25227 : ∀ i, w i ∈ R := fun i => by
    simpa only [div_mul_cancel₀ _ hs0] using R.mul_mem (h_step_7802 i) h_step_2664
  have hM1 : 0 < ∑ i, M i ^ 2 + 1 := by positivity
  have hM2 : 0 < max M₀ 1 ^ 2 := by positivity
  refine ⟨max (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have aux_sym_6589 : x.val s ≠ 0 := aux_lem_253 h_step_2664 h_step_40678 hs0 x
  have hs : 0 < ‖x.val s‖ ^ 2 := by positivity
  have he : ∀ i, x.val (w i) = x.val (w i / s) * x.val s := fun i => by
    rw [← aux_lem_585 (h_step_7802 i) h_step_2664, div_mul_cancel₀ _ hs0]
  have aux_sym_10764 : aux_sym_1914 (x.aux_sym_317 w) ≤ (∑ i, M i ^ 2 + 1) * ‖x.val s‖ ^ 2 := by
    calc aux_sym_1914 (x.aux_sym_317 w) = ∑ i, ‖x.val (w i / s)‖ ^ 2 * ‖x.val s‖ ^ 2 := by
          simp only [aux_sym_1914, aux_sym_7939.aux_sym_317, he, norm_mul, mul_pow]
      _ ≤ ∑ i, M i ^ 2 * ‖x.val s‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by gcongr; exact hM i ζ hζ
      _ ≤ (∑ i, M i ^ 2 + 1) * ‖x.val s‖ ^ 2 := by
          rw [← Finset.sum_mul]; gcongr; linarith
  have h_step_7145 : ‖x.val s‖ ^ 2 ≤ max M₀ 1 ^ 2 * aux_sym_1914 (x.aux_sym_317 w) := by
    have hsj : x.val s = x.val (s / w j) * x.val (w j) := by
      rw [← aux_lem_585 (aux_lem_21301 A hR b hj) (h_step_25227 j), div_mul_cancel₀ _ hj0]
    have hle : ‖x.val (w j)‖ ^ 2 ≤ aux_sym_1914 (x.aux_sym_317 w) :=
      Finset.single_le_sum (f := fun i => ‖x.aux_sym_317 w i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
    rw [hsj, norm_mul, mul_pow]
    gcongr
    exact (h_step_7816 ζ hζ).trans (le_max_left _ _)
  have hn : 0 < aux_sym_1914 (x.aux_sym_317 w) := by
    by_contra h
    nlinarith [not_lt.mp h]
  refine ⟨aux_sym_6589, ?_⟩
  rw [Function.comp_apply, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log hn aux_sym_10764
    rw [Real.log_mul hM1.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2))]
  · have h := Real.log_le_log hs h_step_7145
    rw [Real.log_mul hM2.ne' hn.ne'] at h
    linarith [le_max_right (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2))]

end subalgebra_aux

section auxDef_5636
variable (A : AuxNs5089 k K n) {R : Subalgebra k K} {U : aux_sym_2191 (aux_sym_7939 R) n}

private lemma aux_lem_31421 {c : ℕ} (hc : A.auxDef_9412 c) (hR : A.AuxNs1035 R) (hU : DerivationStruct U A.auxDef_261 A.D)
    {ω : Fin A.N → K} (hω : auxDef_7880 A c ω) (h_step_28782 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) :
    U.AuxNs670 (aux_decl_386 A U c ω + (c : ℝ) • U.α) := by
  have hm : ∀ b, A.σ b ^ c * ω b ∈ R := fun b => R.mul_mem (R.pow_mem (hR.1 _) c) (h_step_28782 b).1
  refine ⟨A.N, fun b => aux_sym_7939.val (A.σ b ^ c * ω b), fun b => hU.aux_sym_11016 _ (hm b), fun x _ => ⟨?_, ?_⟩⟩
  · have aux_sym_8036 : ∀ b, x.val (A.σ b ^ c * ω b) ≠ 0 := fun b => by
      refine aux_lem_253 (hm b) ?_ (mul_ne_zero (pow_ne_zero _ (A.ne _)) (hω b).1) x
      rw [mul_inv, ← inv_pow]
      exact R.mul_mem (R.pow_mem (hR.2.2 b).1 c) (h_step_28782 b).2
    show 0 < ∑ b, ‖x.val (A.σ b ^ c * ω b)‖ ^ 2
    exact Finset.sum_pos' (fun b _ => by positivity)
      ⟨⟨0, aux_lt_lem_1076 A hc⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (aux_sym_8036 _)) 2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aux_decl_386, sub_add_cancel]
    rfl

private lemma aux_lem_10279 {c : ℕ} (hR : A.AuxNs1035 R) (hU : DerivationStruct U A.auxDef_261 A.D) {ω : Fin A.N → K}
    (hω : auxDef_7880 A c ω) (h_step_28782 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) {b : Fin A.N} {T : AuxNs444 (aux_sym_7939 R) n}
    (hT : A.AuxNs2932 b T) : T.AuxNs202 (aux_decl_386 A U c ω) (aux_sym_7939.val (ω b) ∘ T.ι) := by
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hF : ∀ b, A.σ b ^ c * ω b ∈ R := fun b => R.mul_mem (R.pow_mem (hσ b) c) (h_step_28782 b).1
  have hg : ∀ b', (A.σ b' / A.σ b) ^ c * (ω b' / ω b) ∈ A.ring b := fun b' => (hω b').2 b
  choose M hM using fun b' => norm_le_lem_84 A hT (hg b')
  obtain ⟨C₀, hC₀⟩ := aux_lem_7627 A hR hU hT
  refine ⟨Real.log (∑ b', M b' ^ 2) + c * C₀, fun ζ hζ => ?_⟩
  obtain ⟨h_step_41279, hα⟩ := hC₀ ζ hζ
  simp only [Function.comp_apply] at h_step_41279 hα ⊢
  set x := T.ι ζ
  have h_step_14704 : x.val (ω b) ≠ 0 := aux_lem_253 (h_step_28782 b).1 (h_step_28782 b).2 (hω b).1 x
  refine ⟨h_step_14704, ?_⟩
  set t : Fin A.N → ℝ := fun b' => ‖x.val (A.σ b' ^ c * ω b')‖ ^ 2 with ht
  have hS : aux_sym_1914 (x.aux_sym_317 fun b' => A.σ b' ^ c * ω b') = ∑ b', t b' := rfl
  have aux_sym_8993 : t b = (‖x.val (A.σ b)‖ ^ 2) ^ c * ‖x.val (ω b)‖ ^ 2 := by
    simp only [ht, aux_lem_585 (R.pow_mem (hσ b) c) (h_step_28782 b).1, aux_lem_531 (hσ b), norm_mul, norm_pow, mul_pow]
    rw [← pow_mul]; ring
  have h_step_17426 : 0 < t b := by rw [aux_sym_8993]; positivity
  have hle : ∀ b', t b' ≤ M b' ^ 2 * t b := by
    intro b'
    have hK : A.σ b' ^ c * ω b' = ((A.σ b' / A.σ b) ^ c * (ω b' / ω b)) * (A.σ b ^ c * ω b) := by
      have h1 : A.σ b ≠ 0 := A.ne _
      have h2 : ω b ≠ 0 := (hω b).1
      rw [div_pow]; field_simp
    have aux_sym_6589 : x.val (A.σ b' ^ c * ω b') =
        x.val ((A.σ b' / A.σ b) ^ c * (ω b' / ω b)) * x.val (A.σ b ^ c * ω b) := by
      rw [hK, aux_lem_585 (aux_lem_21301 A hR b (hg b')) (hF b)]
    simp only [ht, aux_sym_6589, norm_mul, mul_pow]
    gcongr
    exact hM b' ζ hζ
  have h_step_49971 : ∑ b', t b' ≤ (∑ b', M b' ^ 2) * t b := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun b' _ => hle b'
  have h_step_12788 : t b ≤ ∑ b', t b' := Finset.single_le_sum (fun b' _ => by positivity) (Finset.mem_univ b)
  have aux_sym_7333 : 0 < ∑ b', M b' ^ 2 := by
    by_contra h
    nlinarith [not_lt.mp h]
  have h_step_28299 : Real.log (t b) ≤ Real.log (∑ b', t b') := Real.log_le_log h_step_17426 h_step_12788
  have h_step_11388 : Real.log (∑ b', t b') ≤ Real.log (∑ b', M b' ^ 2) + Real.log (t b) := by
    rw [← Real.log_mul aux_sym_7333.ne' h_step_17426.ne']; exact Real.log_le_log (h_step_17426.trans_le h_step_12788) h_step_49971
  have h_step_15171 : Real.log (t b) = c * Real.log (‖x.val (A.σ b)‖ ^ 2) + Real.log (‖x.val (ω b)‖ ^ 2) := by
    rw [aux_sym_8993, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  have e1 := mul_le_mul_of_nonneg_left hα1 hc0
  have e2 := mul_le_mul_of_nonneg_left hα2 hc0
  unfold aux_decl_386
  rw [hS, abs_le]
  constructor <;> nlinarith

end auxDef_5636

theorem aux_lem_19867 : auxDef_5362 := by
  intro _ k K _ _ _ _ n c A R U hc hR hU
  refine ⟨fun ω hω h_step_28782 => ⟨aux_lem_31421 A hc hR hU hω h_step_28782,
    fun b T hT _ => aux_lem_10279 A hR hU hω h_step_28782 hT⟩, fun b T hT hon => ⟨fun s hs =>
    complex_deriv_of_derivation_lem hU hon hs, fun r w s hs0 h_step_2664 h_step_40678 hw ⟨j, hj, hj0⟩ =>
    log_lem_42 A hR hT w hs0 h_step_2664 h_step_40678 hw hj hj0⟩⟩

end aux_sym_5167.aux_sym_7962.Cone
