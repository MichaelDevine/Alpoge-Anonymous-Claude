import Proofs.General.AuxLemmas941

noncomputable section

open Metric Set

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459 (AuxStruct22 aux_sym_1914 AuxNs4911)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

namespace AuxStruct20
variable {y : Fin d → K} (A : AuxStruct20 k y n) {R : Subalgebra k K}

private lemma aux_mem_lem_2301 (b : Fin A.N) (i : Fin A.M) : A.w i / A.σ b ∈ A.ring b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private lemma aux_lem_21301 (hR : A.AuxNs1035 R) (b : Fin A.N) : A.ring b ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simpa only [div_eq_mul_inv, SetLike.mem_coe] using R.mul_mem (hR.1 i) (hR.2.2 b).1

private lemma aux_mem_lem_1718 (b : Fin A.N) (i : Fin n) : A.z b i ∈ A.ring b :=
  ((A.aux_sym_7565 b).2.mem i).1

private lemma aux_mem_lem_236 (b : Fin A.N) : AuxNs225 (A.a b) (A.z b) ∈ A.ring b := Subalgebra.prod_mem _ fun i _ => A.aux_mem_lem_1718 b i

private lemma aux_ne_zero_lem_1143 (b : Fin A.N) : AuxNs225 (A.a b) (A.z b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ((A.aux_sym_7565 b).2.mem i).2

private lemma aux_mem_lem_638 (hR : A.AuxNs1035 R) (b : Fin A.N) : A.auxDef_8304 b ∈ R := by
  have : (AuxNs225 (A.a b) (A.z b))⁻¹ ∈ R := by
    rw [AuxNs225, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (hR.2.2 b).2.2.2 i
  simpa only [auxDef_8304, div_eq_mul_inv] using R.mul_mem (hR.2.2 b).2.1 this

private lemma aux_mem_lem_1317 (hR : A.AuxNs1035 R) (b : Fin A.N) : (A.auxDef_8304 b)⁻¹ ∈ R := by
  rw [auxDef_8304, inv_div]
  simpa only [div_eq_mul_inv] using R.mul_mem (A.aux_lem_21301 hR b (A.aux_mem_lem_236 b)) (hR.2.2 b).2.2.1

private lemma aux_ne_zero_lem_584 {c : ℕ} (hc : A.auxDef_9412 c) (b : Fin A.N) : A.auxDef_8304 b ≠ 0 := div_ne_zero (hc.2 b).1 (A.aux_ne_zero_lem_1143 b)

private lemma aux_lt_lem_1076 {c : ℕ} (hc : A.auxDef_9412 c) : 0 < A.N := by
  obtain ⟨b, -⟩ := hc.1 ⊤ fun _ => trivial
  exact Fin.pos b

end AuxStruct20

variable [Algebra k ℂ]

section Values
variable {R : Subalgebra k K}

private lemma aux_sym_6400 {s : K} (hs : s ∈ R) (φ : aux_sym_7939 R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp only [aux_sym_7939.val, hs, dite_true]

private lemma aux_lem_319 (φ : aux_sym_7939 R) : φ.val (1 : K) = 1 := by
  rw [aux_sym_6400 R.one_mem]; exact map_one (show R →ₐ[k] ℂ from φ)

private lemma aux_sym_290 (φ : aux_sym_7939 R) : φ.val (0 : K) = 0 := by
  rw [aux_sym_6400 R.zero_mem]; exact map_zero (show R →ₐ[k] ℂ from φ)

private lemma aux_lem_585 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : aux_sym_7939 R) : φ.val (s * t) = φ.val s * φ.val t := by
  rw [aux_sym_6400 (R.mul_mem hs ht), aux_sym_6400 hs, aux_sym_6400 ht]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma aux_lem_432 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : aux_sym_7939 R) : φ.val (s - t) = φ.val s - φ.val t := by
  rw [aux_sym_6400 (R.sub_mem hs ht), aux_sym_6400 hs, aux_sym_6400 ht]
  exact map_sub (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma aux_lem_531 {s : K} (hs : s ∈ R) (m : ℕ) (φ : aux_sym_7939 R) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [aux_sym_6400 (R.pow_mem hs m), aux_sym_6400 hs]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ m

private lemma aux_lem_14696 {ι : Type} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, f i ∈ R) (φ : aux_sym_7939 R) :
    φ.val (∏ i ∈ S, f i) = ∏ i ∈ S, φ.val (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [aux_lem_319]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      aux_lem_585 (hf i (Finset.mem_insert_self i S)) (R.prod_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma aux_lem_253 {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) (φ : aux_sym_7939 R) : φ.val s ≠ 0 := by
  intro h
  have := aux_lem_585 hs hs' φ
  rw [mul_inv_cancel₀ h0, aux_lem_319, h, zero_mul] at this
  exact one_ne_zero this

private lemma aux_sym_380 (s : K) : Continuous fun φ : aux_sym_7939 R => φ.val s := by
  have : Continuous fun φ : aux_sym_7939 R => fun s : K => φ.val s := continuous_induced_dom
  exact (continuous_apply s).comp this

end Values

namespace AuxStruct20
variable {y : Fin d → K} (A : AuxStruct20 k y n) {R : Subalgebra k K}

private lemma aux_eq_lem_1313 (φ : aux_sym_7939 R) : aux_sym_1914 (φ.aux_sym_317 (A.w ∘ A.o)) = 1 + aux_sym_1914 (φ.aux_sym_317 A.auxDef_261) := by
  simp only [aux_sym_1914, aux_sym_7939.aux_sym_317, Function.comp_apply, Fin.sum_univ_succ, A.one, aux_lem_319, norm_one, one_pow, AuxStruct20.auxDef_261]

private lemma norm_le_lem_153 (hR : A.AuxNs1035 R) (hB : AuxNs377 R) (b : Fin A.N) :
    ∃ B : ℝ, ∀ φ : aux_sym_7939 R, ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + aux_sym_1914 (φ.aux_sym_317 A.auxDef_261)) := by
  obtain ⟨B, hB⟩ := hB (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun _ => hR.1 _) (hR.1 _) (A.dom (A.s b)).1
  exact ⟨B, fun φ => (hB φ).trans_eq (by rw [A.aux_eq_lem_1313 φ])⟩

omit [Algebra k ℂ] in
private lemma aux_lem_33237 {c : ℕ} (hc : A.auxDef_9412 c) (b : Fin A.N) (t : K)
    (ht : ∀ b', (A.σ b / A.σ b') ^ c * t ∈ A.ring b') : AuxNs4911 k (fun j => A.w (A.o j) ^ c) (A.σ b ^ c * t) := by
  intro O hO
  obtain ⟨b', hb'⟩ := hc.1 O hO
  obtain ⟨j, hj⟩ := (A.dom (A.s b')).1 O hO
  refine ⟨j, ?_⟩
  have aux_sym_8036 : A.σ b' ≠ 0 := A.ne b'
  have e : A.σ b ^ c * t = (A.σ b / A.σ b') ^ c * t * A.σ b' ^ c := by
    rw [div_pow, mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero c aux_sym_8036)]
  rw [e, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_of_le ((O.valuation_le_one_iff _).mpr (hb' _ (ht b')))
    (pow_le_pow_left₀ zero_le hj c)

private lemma aux_lem_21287 {c : ℕ} (hc : A.auxDef_9412 c) (hR : A.AuxNs1035 R) (hB : AuxNs377 R) (b : Fin A.N) :
    ∃ C : ℝ, ∀ φ : aux_sym_7939 R, ‖φ.val (A.σ b)‖ ^ (2 * c) * (1 + aux_sym_1914 (φ.aux_sym_317 (A.z b))) ≤ C * (1 + aux_sym_1914 (φ.aux_sym_317 A.auxDef_261)) ^ c := by
  have hσ : A.σ b ∈ R := hR.1 _
  have hg : ∀ j, A.w (A.o j) ^ c ∈ R := fun j => pow_mem (hR.1 _) c
  have hz : ∀ i, A.z b i ∈ R := fun i => A.aux_lem_21301 hR b (A.aux_mem_lem_1718 b i)
  obtain ⟨B₀, hB₀⟩ := hB (Fin (n + 1)) (fun j => A.w (A.o j) ^ c) (A.σ b ^ c) hg (pow_mem hσ c) (by
    simpa using A.aux_lem_33237 hc b 1 fun b' => by
      rw [mul_one]; exact pow_mem (A.aux_mem_lem_2301 b' (A.s b)) c)
  choose B hB' using fun i => hB (Fin (n + 1)) (fun j => A.w (A.o j) ^ c) (A.σ b ^ c * A.z b i) hg
    (mul_mem (pow_mem hσ c) (hz i)) (A.aux_lem_33237 hc b _ fun b' => ((hc.2 b).2.2.2 b').1 i)
  have hG : ∀ φ : aux_sym_7939 R, aux_sym_1914 (φ.aux_sym_317 fun j => A.w (A.o j) ^ c) ≤ (n + 1) * (1 + aux_sym_1914 (φ.aux_sym_317 A.auxDef_261)) ^ c := by
    intro φ
    rw [← A.aux_eq_lem_1313 φ]
    have h1 : ∀ j, ‖φ.aux_sym_317 (fun j => A.w (A.o j) ^ c) j‖ ^ 2 ≤ aux_sym_1914 (φ.aux_sym_317 (A.w ∘ A.o)) ^ c := fun j => by
      have := Finset.single_le_sum (f := fun i => ‖φ.aux_sym_317 (A.w ∘ A.o) i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j)
      simp only [aux_sym_7939.aux_sym_317, Function.comp_apply] at this ⊢
      rw [aux_lem_531 (hR.1 _), norm_pow, ← pow_mul, mul_comm c 2, pow_mul]
      exact pow_le_pow_left₀ (by positivity) this c
    calc aux_sym_1914 _ ≤ ∑ _j : Fin (n + 1), aux_sym_1914 (φ.aux_sym_317 (A.w ∘ A.o)) ^ c := Finset.sum_le_sum fun j _ => h1 j
      _ = _ := by simp
  refine ⟨(|B₀| + ∑ i, |B i|) * (n + 1), fun φ => ?_⟩
  have h_step_41509 : 0 ≤ aux_sym_1914 (φ.aux_sym_317 fun j => A.w (A.o j) ^ c) := Finset.sum_nonneg fun _ _ => by positivity
  have e0 : ‖φ.val (A.σ b)‖ ^ (2 * c) = ‖φ.val (A.σ b ^ c)‖ ^ 2 := by
    rw [aux_lem_531 hσ, norm_pow, ← pow_mul, mul_comm]
  have e1 : ∀ i, ‖φ.val (A.σ b)‖ ^ (2 * c) * ‖φ.aux_sym_317 (A.z b) i‖ ^ 2 = ‖φ.val (A.σ b ^ c * A.z b i)‖ ^ 2 := by
    intro i
    rw [aux_lem_585 (pow_mem hσ c) (hz i), aux_lem_531 hσ, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm c 2]
    rfl
  calc ‖φ.val (A.σ b)‖ ^ (2 * c) * (1 + aux_sym_1914 (φ.aux_sym_317 (A.z b)))
      = ‖φ.val (A.σ b ^ c)‖ ^ 2 + ∑ i, ‖φ.val (A.σ b ^ c * A.z b i)‖ ^ 2 := by
        rw [mul_add, mul_one, aux_sym_1914, Finset.mul_sum]; simp only [e1]; rw [e0]
    _ ≤ B₀ * aux_sym_1914 (φ.aux_sym_317 fun j => A.w (A.o j) ^ c) + ∑ i, B i * aux_sym_1914 (φ.aux_sym_317 fun j => A.w (A.o j) ^ c) :=
        add_le_add (hB₀ φ) (Finset.sum_le_sum fun i _ => hB' i φ)
    _ ≤ (|B₀| + ∑ i, |B i|) * aux_sym_1914 (φ.aux_sym_317 fun j => A.w (A.o j) ^ c) := by
        rw [add_mul, Finset.sum_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) h_step_41509)
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_abs_self _) h_step_41509)
    _ ≤ (|B₀| + ∑ i, |B i|) * ((n + 1) * (1 + aux_sym_1914 (φ.aux_sym_317 A.auxDef_261)) ^ c) :=
        mul_le_mul_of_nonneg_left (hG φ) (by positivity)
    _ = _ := by ring

private lemma AuxNs2932.aux_decl_408 {b : Fin A.N} {T : AuxNs444 (aux_sym_7939 R) n}
    (hT : A.AuxNs2932 b T) {s : K} (hs : s ∈ A.ring b) :
    ∃ C : ℝ, ∀ ζ ∈ T.aux_sym_94, ‖(T.ι ζ).val s‖ ≤ C := by
  obtain ⟨Φ, hΦ, -, h_step_37673⟩ := hT.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall T.c (2 * T.r)).exists_bound_of_continuousOn
    ((aux_sym_380 (R := A.ring b) s).comp_continuousOn hΦ)
  exact ⟨C, fun ζ hζ => (h_step_37673 ζ hζ s hs).symm ▸ hC ζ (ball_subset_closedBall hζ.1)⟩

variable {U : aux_sym_2191 (aux_sym_7939 R) n}

private lemma aux_lem_11269 {c : ℕ} (hc : A.auxDef_9412 c) (hR : A.AuxNs1035 R) (hU : DerivationStruct U A.auxDef_261 A.D) :
    U.AuxNs670 (A.aux_sym_257 U c + (c : ℝ) • U.α) := by
  have hm : ∀ b, A.σ b ^ c * A.auxDef_8304 b ∈ R := fun b => R.mul_mem (R.pow_mem (hR.1 _) c) (A.aux_mem_lem_638 hR b)
  refine ⟨A.N, fun b => aux_sym_7939.val (A.σ b ^ c * A.auxDef_8304 b), fun b => hU.aux_sym_11016 _ (hm b), fun x _ => ⟨?_, ?_⟩⟩
  · have aux_sym_8036 : ∀ b, x.val (A.σ b ^ c * A.auxDef_8304 b) ≠ 0 := fun b => by
      refine aux_lem_253 (hm b) ?_ (mul_ne_zero (pow_ne_zero _ (A.ne _)) (A.aux_ne_zero_lem_584 hc b)) x
      rw [mul_inv, ← inv_pow]
      exact R.mul_mem (R.pow_mem (hR.2.2 b).1 c) (A.aux_mem_lem_1317 hR b)
    show 0 < ∑ b, ‖x.val (A.σ b ^ c * A.auxDef_8304 b)‖ ^ 2
    exact Finset.sum_pos' (fun b _ => by positivity)
      ⟨⟨0, A.aux_lt_lem_1076 hc⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (aux_sym_8036 _)) 2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, AuxStruct20.aux_sym_257, sub_add_cancel]
    rfl

private lemma aux_lem_7627 (hR : A.AuxNs1035 R) (hU : DerivationStruct U A.auxDef_261 A.D) {b : Fin A.N} {T : AuxNs444 (aux_sym_7939 R) n}
    (hT : A.AuxNs2932 b T) : T.AuxNs202 U.α (aux_sym_7939.val (A.σ b) ∘ T.ι) := by
  have h_step_16227 : A.σ b ∈ R := hR.1 (A.s b)
  have h_step_41279 : A.σ b ≠ 0 := A.ne b
  choose C hC using fun i : Fin (n + 1) => AuxNs2932.aux_decl_408 A hT (A.aux_mem_lem_2301 b (A.o i))
  obtain ⟨B, hB⟩ := A.norm_le_lem_153 hR hU.aux_sym_5639 b
  have hM : 0 < ∑ i, C i ^ 2 + 1 := by positivity
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have aux_sym_6589 : x.val (A.σ b) ≠ 0 := aux_lem_253 h_step_16227 (hR.2.2 b).1 h_step_41279 x
  have hs : 0 < ‖x.val (A.σ b)‖ ^ 2 := by positivity
  have ht : 0 < 1 + aux_sym_1914 (x.aux_sym_317 A.auxDef_261) := by unfold aux_sym_1914; positivity
  have aux_sym_10764 : 1 + aux_sym_1914 (x.aux_sym_317 A.auxDef_261) ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
    rw [← A.aux_eq_lem_1313 x]
    calc ∑ i, ‖x.aux_sym_317 (A.w ∘ A.o) i‖ ^ 2 ≤ ∑ i, ‖x.val (A.σ b)‖ ^ 2 * C i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : x.aux_sym_317 (A.w ∘ A.o) i = x.val (A.σ b) * x.val (A.w (A.o i) / A.σ b) := by
            rw [← aux_lem_585 h_step_16227 (A.aux_lem_21301 hR b (A.aux_mem_lem_2301 b (A.o i))), mul_div_cancel₀ _ h_step_41279]; rfl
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

private lemma aux_lem_15135 (hy : Function.Injective y) (hR : A.AuxNs1035 R) {b : Fin A.N} {T : AuxNs444 (aux_sym_7939 R) n} (hT : A.AuxNs2932 b T) :
    T.AuxNs5304 (aux_sym_7939.aux_sym_317 y) (A.a b) := by
  obtain ⟨Φ, hΦ, h_step_1519, h_step_37673⟩ := hT.2
  obtain ⟨l, hl, hq, hg, hg'⟩ := (A.aux_sym_7565 b).2.monomial
  set q : Fin d → K := fun j => y j / y l
  set m : K := ∏ i, A.z b i ^ A.a b i
  have h_step_14299 : ∀ j, q j ∈ A.ring b := hq
  have hgm : aux_sym_10411 q / m ∈ A.ring b := hg
  have h_step_15236 : m / aux_sym_10411 q ∈ A.ring b := hg'
  have h_step_53201 : m ∈ A.ring b := prod_mem fun i _ => pow_mem (A.aux_mem_lem_1718 b i) _
  have h_step_52882 : aux_sym_10411 q ∈ A.ring b := prod_mem fun i _ => prod_mem fun j _ => sub_mem (h_step_14299 i) (h_step_14299 j)
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ((A.aux_sym_7565 b).2.mem i).2
  have hg0 : aux_sym_10411 q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hy ((div_left_inj' hl).mp h)).symm
  have hK := isCompact_closedBall T.c (2 * T.r)
  have hcont : ∀ s : K, ContinuousOn (fun ζ => (Φ ζ).val s) (closedBall T.c (2 * T.r)) :=
    fun s => (aux_sym_380 s).comp_continuousOn hΦ
  have hY : ContinuousOn (fun ζ => (Φ ζ).aux_sym_317 q) (closedBall T.c (2 * T.r)) :=
    continuousOn_pi.mpr fun j => hcont (q j)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hY
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (hcont (aux_sym_10411 q / m))
  obtain ⟨C₃, h_step_28926⟩ := hK.exists_bound_of_continuousOn (hcont (m / aux_sym_10411 q))
  refine ⟨l, fun ζ => (Φ ζ).aux_sym_317 q, max C₁ (max C₂ C₃), hY.mono ball_subset_closedBall, fun ζ hζ => ?_,
    fun ζ hζ => ?_⟩
  · funext j
    rw [Pi.smul_apply, smul_eq_mul]
    show (T.ι ζ).val (y j) = (T.ι ζ).val (y l) * (Φ ζ).val (q j)
    rw [← h_step_37673 ζ hζ (q j) (h_step_14299 j), ← aux_lem_585 (hR.2.1 l).1 (A.aux_lem_21301 hR b (h_step_14299 j)), mul_div_cancel₀ _ hl]
  have hζ' := ball_subset_closedBall hζ
  have hm : ∏ i, ζ i ^ A.a b i = (Φ ζ).val m := by
    rw [aux_lem_14696 _ _ fun i _ => pow_mem (A.aux_mem_lem_1718 b i) _]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [aux_lem_531 (A.aux_mem_lem_1718 b i), ← congrFun (h_step_1519 ζ hζ') i]; rfl
  have aux_sym_3898 : aux_sym_10411 ((Φ ζ).aux_sym_317 q) = (Φ ζ).val (aux_sym_10411 q) := by
    unfold aux_sym_10411
    rw [aux_lem_14696 _ _ fun i _ => prod_mem fun j _ => sub_mem (h_step_14299 i) (h_step_14299 j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [aux_lem_14696 _ _ fun j _ => sub_mem (h_step_14299 i) (h_step_14299 j)]
    exact Finset.prod_congr rfl fun j _ => (aux_lem_432 (h_step_14299 i) (h_step_14299 j) _).symm
  have e₁ : (Φ ζ).val (aux_sym_10411 q) = (Φ ζ).val (aux_sym_10411 q / m) * (Φ ζ).val m := by
    rw [← aux_lem_585 hgm h_step_53201, div_mul_cancel₀ _ hm0]
  have e₂ : (Φ ζ).val m = (Φ ζ).val (m / aux_sym_10411 q) * (Φ ζ).val (aux_sym_10411 q) := by
    rw [← aux_lem_585 h_step_15236 h_step_52882, div_mul_cancel₀ _ hg0]
  refine ⟨(hC₁ ζ hζ').trans (le_max_left _ _), ?_, ?_⟩
  · rw [hm, aux_sym_3898, e₂, norm_mul]
    exact mul_le_mul_of_nonneg_right ((h_step_28926 ζ hζ').trans ((le_max_right _ _).trans (le_max_right _ _)))
      (norm_nonneg _)
  · rw [hm, aux_sym_3898, e₁, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC₂ ζ hζ').trans ((le_max_left _ _).trans (le_max_right _ _)))
      (norm_nonneg _)

private lemma aux_lem_1685 {c : ℕ} (hc : A.auxDef_9412 c) (hR : A.AuxNs1035 R) (hU : DerivationStruct U A.auxDef_261 A.D) {b : Fin A.N}
    {T : AuxNs444 (aux_sym_7939 R) n} (hT : A.AuxNs2932 b T) (hon : T.AuxNs6217 U) :
    T.AuxNs202 (A.aux_sym_257 U c) fun ζ => T.J (T.ι ζ) / AuxNs225 (A.a b) ζ := by
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hF : ∀ b, A.σ b ^ c * A.auxDef_8304 b ∈ R := fun b => R.mul_mem (R.pow_mem (hσ b) c) (A.aux_mem_lem_638 hR b)
  have hg : ∀ b', (A.σ b' / A.σ b) ^ c * (A.auxDef_8304 b' / A.auxDef_8304 b) ∈ A.ring b := fun b' => ((hc.2 b').2.2.2 b).2.2
  choose M hM using fun b' => AuxNs2932.aux_decl_408 A hT (hg b')
  obtain ⟨C₀, hC₀⟩ := A.aux_lem_7627 hR hU hT
  refine ⟨Real.log (∑ b', M b' ^ 2) + c * C₀, fun ζ hζ => ?_⟩
  obtain ⟨h_step_30220, hpx⟩ := hon.2.2.2.2 ζ hζ
  obtain ⟨h_step_41279, hα⟩ := hC₀ ζ hζ
  simp only [Function.comp_apply] at h_step_41279 hα ⊢
  set x := T.ι ζ
  obtain ⟨hp, aux_sym_5952⟩ := hT.1 x h_step_30220
  have h_step_7725 : AuxNs225 (A.a b) ζ = x.val (AuxNs225 (A.a b) (A.z b)) := by
    rw [← hpx, hp]; unfold AuxNs225
    rw [aux_lem_14696 _ _ fun i _ => A.aux_lem_21301 hR b (A.aux_mem_lem_1718 b i)]; rfl
  have hvol : x.val (A.aux_sym_10069 b) = x.val (A.auxDef_8304 b) * x.val (AuxNs225 (A.a b) (A.z b)) := by
    rw [← aux_lem_585 (A.aux_mem_lem_638 hR b) (A.aux_lem_21301 hR b (A.aux_mem_lem_236 b))]
    congr 1; unfold auxDef_8304; field_simp [A.aux_ne_zero_lem_1143 b]
  have h_step_1897 : x.val (A.aux_sym_10069 b) ≠ 0 := aux_lem_253 (hR.2.2 b).2.1 (hR.2.2 b).2.2.1 (hc.2 b).1 x
  have h_step_14704 : x.val (A.auxDef_8304 b) ≠ 0 :=
    aux_lem_253 (A.aux_mem_lem_638 hR b) (A.aux_mem_lem_1317 hR b) (A.aux_ne_zero_lem_584 hc b) x
  have hw0 : x.val (AuxNs225 (A.a b) (A.z b)) ≠ 0 := right_ne_zero_of_mul (hvol ▸ h_step_1897)
  have hq : T.J x / AuxNs225 (A.a b) ζ = x.val (A.auxDef_8304 b) := by
    rw [aux_sym_5952, h_step_7725, hvol, mul_div_assoc, div_self hw0, mul_one]
  rw [hq]
  refine ⟨h_step_14704, ?_⟩
  set t : Fin A.N → ℝ := fun b' => ‖x.val (A.σ b' ^ c * A.auxDef_8304 b')‖ ^ 2 with ht
  have hS : aux_sym_1914 (x.aux_sym_317 fun b' => A.σ b' ^ c * A.auxDef_8304 b') = ∑ b', t b' := rfl
  have aux_sym_8993 : t b = (‖x.val (A.σ b)‖ ^ 2) ^ c * ‖x.val (A.auxDef_8304 b)‖ ^ 2 := by
    simp only [ht, aux_lem_585 (R.pow_mem (hσ b) c) (A.aux_mem_lem_638 hR b), aux_lem_531 (hσ b), norm_mul, norm_pow, mul_pow]
    rw [← pow_mul]; ring
  have h_step_17426 : 0 < t b := by rw [aux_sym_8993]; positivity
  have hle : ∀ b', t b' ≤ M b' ^ 2 * t b := by
    intro b'
    have hK : A.σ b' ^ c * A.auxDef_8304 b' = ((A.σ b' / A.σ b) ^ c * (A.auxDef_8304 b' / A.auxDef_8304 b)) * (A.σ b ^ c * A.auxDef_8304 b) := by
      have h1 : A.σ b ≠ 0 := A.ne _
      have h2 := A.aux_ne_zero_lem_584 hc b
      rw [div_pow]; field_simp
    have aux_sym_6589 : x.val (A.σ b' ^ c * A.auxDef_8304 b') =
        x.val ((A.σ b' / A.σ b) ^ c * (A.auxDef_8304 b' / A.auxDef_8304 b)) * x.val (A.σ b ^ c * A.auxDef_8304 b) := by
      rw [hK, aux_lem_585 (A.aux_lem_21301 hR b (hg b')) (hF b)]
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
  have h_step_15171 : Real.log (t b) = c * Real.log (‖x.val (A.σ b)‖ ^ 2) + Real.log (‖x.val (A.auxDef_8304 b)‖ ^ 2) := by
    rw [aux_sym_8993, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  have e1 := mul_le_mul_of_nonneg_left hα1 hc0
  have e2 := mul_le_mul_of_nonneg_left hα2 hc0
  unfold AuxStruct20.aux_sym_257
  rw [hS]
  rw [abs_le]; constructor <;> nlinarith

private lemma aux_sym_6697 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma exp_eq_lem_49 {U : aux_sym_2191 (aux_sym_7939 R) n} (hU : DerivationStruct U A.auxDef_261 A.D) (c : ℕ) (x : aux_sym_7939 R) :
    Real.exp (c * U.α x) = (1 + aux_sym_1914 (x.aux_sym_317 A.auxDef_261)) ^ c := by
  rw [Real.exp_nat_mul, aux_sym_2191.α, hU.proj, Real.exp_log (by linarith [aux_sym_6697 (x.aux_sym_317 A.auxDef_261)])]

private lemma norm_exp_le_lem_24 {c : ℕ} (hc : A.auxDef_9412 c) (hR : A.AuxNs1035 R) (hU : DerivationStruct U A.auxDef_261 A.D) {b : Fin A.N}
    {T : AuxNs444 (aux_sym_7939 R) n} (hT : A.AuxNs2932 b T) : ∃ C : ℝ, ∀ x ∈ T.V.Ω,
      ‖x.val (A.σ b)‖ ^ (2 * c) * (1 + aux_sym_1914 (T.V.p x)) ≤ C * Real.exp (c * U.α x) := by
  obtain ⟨C, hC⟩ := A.aux_lem_21287 hc hR hU.aux_sym_5639 b
  refine ⟨C, fun x hx => ?_⟩
  rw [(hT.1 x hx).1, A.exp_eq_lem_49 hU]
  exact hC x

private lemma norm_exp_le_lem_36 {c : ℕ} (hc : A.auxDef_9412 c) (hR : A.AuxNs1035 R) (hU : DerivationStruct U A.auxDef_261 A.D) {b b' : Fin A.N}
    {T T' : AuxNs444 (aux_sym_7939 R) n} (hT : A.AuxNs2932 b T) (hT' : A.AuxNs2932 b' T') (h_step_24504 : T'.AuxNs6217 U) :
    ∃ C : ℝ, ∀ ζ ∈ T'.aux_sym_94, ∀ x ∈ T.V.Ω, x = T'.ι ζ →
      ‖x.val (A.σ b)‖ ^ (2 * c) * ‖T'.J x‖ ^ 2 ≤ C * Real.exp (c * U.α x) * ‖T.J x‖ ^ 2 := by
  have hmem := ((hc.2 b).2.2.2 b').2.1
  obtain ⟨C, hC⟩ := AuxNs2932.aux_decl_408 A hT' hmem
  obtain ⟨B, hB⟩ := A.norm_le_lem_153 hR hU.aux_sym_5639 b'
  refine ⟨C ^ 2 * B ^ c, fun ζ hζ x hx h_step_48369 => ?_⟩
  have hx' : x ∈ T'.V.Ω := by rw [h_step_48369]; exact (h_step_24504.2.2.2.2 ζ hζ).1
  rw [(hT.1 x hx).2, (hT'.1 x hx').2, A.exp_eq_lem_49 hU]
  set g := (A.σ b / A.σ b') ^ c * (A.aux_sym_10069 b' / A.aux_sym_10069 b)
  have hg : g ∈ R := A.aux_lem_21301 hR b' hmem
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have aux_sym_6589 : ∀ b, A.aux_sym_10069 b ∈ R := fun b => (hR.2.2 b).2.1
  have hK : A.σ b ^ c * A.aux_sym_10069 b' = g * A.σ b' ^ c * A.aux_sym_10069 b := by
    have h1 : A.σ b' ≠ 0 := A.ne _
    have h2 : A.aux_sym_10069 b ≠ 0 := (hc.2 b).1
    simp only [g, div_pow]; field_simp
  have aux_sym_1515 : x.val (A.σ b) ^ c * x.val (A.aux_sym_10069 b') = x.val g * x.val (A.σ b') ^ c * x.val (A.aux_sym_10069 b) := by
    rw [← aux_lem_531 (hσ b), ← aux_lem_585 (R.pow_mem (hσ b) c) (aux_sym_6589 b'), hK,
      aux_lem_585 (R.mul_mem hg (R.pow_mem (hσ b') c)) (aux_sym_6589 b), aux_lem_585 hg (R.pow_mem (hσ b') c), aux_lem_531 (hσ b')]
  have h_step_46364 : ‖x.val g‖ ≤ C := by rw [h_step_48369]; exact hC ζ hζ
  have hn := congrArg (fun z => ‖z‖ ^ 2) aux_sym_1515
  simp only [norm_mul, norm_pow, mul_pow] at hn
  have hB' := hB x
  have hB0 : 0 ≤ B := by
    by_contra h
    have : B * (1 + aux_sym_1914 (x.aux_sym_317 A.auxDef_261)) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by linarith [aux_sym_6697 (x.aux_sym_317 A.auxDef_261)])
    linarith [sq_nonneg ‖x.val (A.σ b')‖]
  calc ‖x.val (A.σ b)‖ ^ (2 * c) * ‖x.val (A.aux_sym_10069 b')‖ ^ 2
      = ‖x.val g‖ ^ 2 * (‖x.val (A.σ b')‖ ^ 2) ^ c * ‖x.val (A.aux_sym_10069 b)‖ ^ 2 := by
        have e1 : ‖x.val (A.σ b)‖ ^ (2 * c) = (‖x.val (A.σ b)‖ ^ c) ^ 2 := by rw [← pow_mul, mul_comm]
        have e2 : (‖x.val (A.σ b')‖ ^ 2) ^ c = (‖x.val (A.σ b')‖ ^ c) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        rw [e1, e2]; exact hn
    _ ≤ C ^ 2 * (B * (1 + aux_sym_1914 (x.aux_sym_317 A.auxDef_261))) ^ c * ‖x.val (A.aux_sym_10069 b)‖ ^ 2 := by
        gcongr
    _ = C ^ 2 * B ^ c * (1 + aux_sym_1914 (x.aux_sym_317 A.auxDef_261)) ^ c * ‖x.val (A.aux_sym_10069 b)‖ ^ 2 := by rw [mul_pow]; ring

end AuxStruct20

private lemma of_subalgebra_lem_55 {y : Fin (d + 2) → K} (A : AuxStruct20 k y n) {R : Subalgebra k K} {U : aux_sym_2191 (aux_sym_7939 R) n}
    (hy : Function.Injective y) (h0 : y 0 = 0) (h1 : y 1 = 1) (hR : A.AuxNs1035 R) (hU : DerivationStruct U A.auxDef_261 A.D) :
    U.continuousDef_25 (aux_sym_7939.aux_sym_317 y) := by
  refine ⟨continuous_pi fun i => aux_sym_380 (y i), fun φ => ⟨fun i j hij => ?_, ?_, ?_⟩,
    fun i => hU.aux_sym_11016 _ (hR.2.1 i).1⟩
  · by_contra h
    refine aux_lem_253 (R.sub_mem (hR.2.1 i).1 (hR.2.1 j).1) ((hR.2.1 i).2 j) (sub_ne_zero.2 (hy.ne h)) φ ?_
    rw [aux_lem_432 (hR.2.1 i).1 (hR.2.1 j).1]
    exact sub_eq_zero.2 hij
  · show φ.val (y 0) = 0
    rw [h0, aux_sym_290]
  · show φ.val (y 1) = 1
    rw [h1, aux_lem_319]

theorem aux_lem_33109 : auxDef_13183 := by
  intro k K _ _ _ _ n d c y A R U hy h0 h1 hc hR hU
  refine ⟨of_subalgebra_lem_55 A hy h0 h1 hR hU, fun N b T hcov hT => ⟨hcov, A.aux_lem_11269 hc hR hU,
    fun γ => (hU.aux_sym_11016 _ (hR.1 (A.s (b γ)))).1, fun γ => A.aux_lem_7627 hR hU (hT γ),
    fun γ => A.aux_lem_15135 hy hR (hT γ), fun γ => A.aux_lem_1685 hc hR hU (hT γ) (hcov.1 γ),
    fun γ => A.norm_exp_le_lem_24 hc hR hU (hT γ), fun γ γ' => A.norm_exp_le_lem_36 hc hR hU (hT γ) (hT γ') (hcov.1 γ')⟩⟩

end aux_sym_5167.aux_sym_7962.aux_sym_279
