import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly23
import Proofs.General.ExpEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786

namespace IntermediateFieldMvpolyNs21

open AuxNs1566 aux_sym_1422 aux_sym_2662 MvPolynomial

noncomputable section

attribute [local instance] Classical.propDecidable

theorem aux_lem_28347 {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) (F : MvPolynomial (Fin n) ℂ)
    (h : ∀ y ∈ aux_sym_1422.mvpolyIdealComplexDef_50 q, aeval y F = 0) : F ∈ q := by
  have : F ∈ vanishingIdeal ℂ (zeroLocus ℂ q) := h
  rwa [vanishingIdeal_zeroLocus_eq_radical, hq.radical] at this

theorem aux_lem_24751 {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) : ∃ y, y ∈ aux_sym_1422.mvpolyIdealComplexDef_50 q := by
  by_contra h
  push Not at h
  exact hq.ne_top ((Ideal.eq_top_iff_one q).2 (aux_lem_28347 hq 1 fun y hy => absurd hy (h y)))

def aux_sym_3475 (phi : auxDef_5472) (N : ℕ) : MvPolynomial (Fin 2) ℚ := if h : 1 ≤ N then (phi N h).choose else 0

theorem mvpoly_complex_iff_lem_6 (phi : auxDef_5472) {N : ℕ} (h : 1 ≤ N) : (aux_sym_3475 phi N).totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] (aux_sym_3475 phi N) = 0 ↔ complexDef_349 N x y := by
  unfold aux_sym_3475; rw [dif_pos h]; exact (phi N h).choose_spec

theorem mvpoly_le_lem_294 (phi : auxDef_5472) (N : ℕ) : (aux_sym_3475 phi N).totalDegree ≤ 2 * N ^ 4 := by
  by_cases h : 1 ≤ N
  · exact (mvpoly_complex_iff_lem_6 phi h).1
  · unfold aux_sym_3475; rw [dif_neg h]; simp

def aux_sym_6220 {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin n) ℂ :=
  map (algebraMap ℚ ℂ) (rename ![i, k] P)

theorem aeval_eq_of_mvpoly_complex_lem_11 {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (y : Fin n → ℂ) :
    aeval y (aux_sym_6220 i k P) = aeval ![y i, y k] P := by
  unfold aux_sym_6220
  rw [aeval_map_algebraMap, aeval_rename]
  have : y ∘ ![i, k] = ![y i, y k] := by
    funext j
    fin_cases j <;> rfl
  rw [this]

theorem mvpoly_le_lem_349 {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) :
    (aux_sym_6220 i k P).totalDegree ≤ P.totalDegree := by
  unfold aux_sym_6220
  refine le_trans (b := (rename ![i, k] P).totalDegree) ?_ (totalDegree_rename_le _ _)
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem complex_coeff_mem_of_intermediate_field_lem {n : ℕ} (K : IntermediateField ℚ ℂ) (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (m : Fin n →₀ ℕ) :
    (aux_sym_6220 i k P).coeff m ∈ (K : Set ℂ) := by
  unfold aux_sym_6220
  rw [coeff_map]
  exact K.algebraMap_mem _

def gen {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ)) : MvPolynomial (Fin n) ℂ :=
  if h : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q' then h.choose
  else 0

theorem aux_lem_20550 {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (h : gen K δ p q' ∉ q') : gen K δ p q' ∈ p ∧ (gen K δ p q').totalDegree ≤ δ ∧ ∀ m, (gen K δ p q').coeff m ∈ K := by
  unfold gen at h ⊢
  by_cases hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q'
  · rw [dif_pos hx]; exact hx.choose_spec.1
  · rw [dif_neg hx] at h; exact absurd q'.zero_mem h

theorem aux_lem_28218 {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q') :
    gen K δ p q' ∈ p ∧ gen K δ p q' ∉ q' := by
  unfold gen; rw [dif_pos hx]; exact ⟨hx.choose_spec.1.1, hx.choose_spec.2⟩

def aux_sym_10817 (ν : ℕ → ℕ) (A D n e : ℕ) : ℕ := 4 * A * D * ν (e ^ ex n ^ (n + 1))
def aux_sym_3610 (ν : ℕ → ℕ) (A B D n e : ℕ) : ℕ := aux_sym_10817 ν A D n e ^ (32 * aux_sym_10288 B)

theorem aux_ne_zero_lem_866 (n : ℕ) : ex n ^ (n + 1) ≠ 0 := by
  apply pow_ne_zero
  have : n + 8 ≤ ex n := by unfold ex; exact aux_le_lem_8309 3 (n + 8)
  omega

theorem aux_mono_lem_95 {ν : ℕ → ℕ} (hν : Monotone ν) (A D n : ℕ) : Monotone (aux_sym_10817 ν A D n) := fun a b hab => by
  unfold aux_sym_10817; exact Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))

theorem aux_le_lem_6533 {ν : ℕ → ℕ} (hν : ∀ x, x ≤ ν x) {A D : ℕ} (hA : 1 ≤ A) (hD : 1 ≤ D) (n e : ℕ) :
    e ≤ aux_sym_10817 ν A D n e := by
  unfold aux_sym_10817
  have h1 : e ≤ e ^ ex n ^ (n + 1) := Nat.le_self_pow (aux_ne_zero_lem_866 n) e
  have h2 : 1 ≤ 4 * A * D := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 4 by norm_num) hA) hD
    simpa using this
  calc e ≤ ν (e ^ ex n ^ (n + 1)) := h1.trans (hν _)
    _ = 1 * ν (e ^ ex n ^ (n + 1)) := (one_mul _).symm
    _ ≤ 4 * A * D * ν (e ^ ex n ^ (n + 1)) := Nat.mul_le_mul_right _ h2

theorem aux_le_lem_4 (n : ℕ) : (n + 1) ^ 2 ≤ 2 ^ (n + 10) := by
  have key : ∀ n : ℕ, (n + 5) ^ 2 ≤ 2 ^ (n + 5) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, pow_succ 2 (n + 5)]
      have h1 : (n + 5 + 1) ^ 2 ≤ 2 * (n + 5) ^ 2 := by ring_nf; nlinarith [sq_nonneg n]
      omega
  calc (n + 1) ^ 2 ≤ (n + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ 2 ^ (n + 5) := key n
    _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem aux_le_lem_6277 {g : ℕ → ℕ} (hg : ∀ x, x ≤ g x) (δ : ℕ) : ∀ j, δ ≤ g^[j] δ
  | 0 => le_rfl
  | j + 1 => by rw [Function.iterate_succ_apply']; exact (aux_le_lem_6277 hg δ j).trans (hg _)

theorem of_mvpoly_ideal_lem_37 {n : ℕ} {K : Set ℂ} {e e' : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (h : mvpolyComplexDef_10 K e q)
    (he : e ≤ e') : mvpolyComplexDef_10 K e' q := by
  unfold mvpolyComplexDef_10 at h ⊢
  intro S hS
  obtain ⟨G, hG, h0, hd, aux_sym_6589, hc⟩ := h S hS
  exact ⟨G, hG, h0, hd.trans he, aux_sym_6589, hc⟩

theorem of_complex_lem_176 {X Y : ℝ} {x : ℂ} (h : AuxNs5915 X x) (hXY : X ≤ Y) : AuxNs5915 Y x := by
  unfold AuxNs5915 at h ⊢
  obtain ⟨τ, a, b, c, e1, e2, aux_sym_7858, aux_sym_755⟩ := h
  exact ⟨τ, a, b, c, e1, e2, aux_sym_7858, aux_sym_755.trans hXY⟩

end

end IntermediateFieldMvpolyNs21

open AuxNs1566 aux_sym_1422 aux_sym_2662 MvPolynomial IntermediateFieldMvpolyNs21

attribute [local instance] Classical.propDecidable in
theorem aux_lem_29753 : intermediateFieldMvpolyIdealDef_8 → aux_sym_3143 → auxDef_5472 → intermediateFieldMvpolyIdealDef_3 → intermediateFieldMvpolyIdealDef_7 := by
  intro tree aux_sym_9003 phi aux_sym_9851 A B ν n δ D K p hyp hFG h_step_2858 h_step_36317 h_step_26491
  have hA : 1 ≤ A := hyp.one
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, hfd, hfr, -⟩ := hFG
    have := Module.finrank_pos (R := aux_sym_1422.C.aux_sym_3604 t) (M := K₀)
    omega
  have hk : 1 ≤ aux_sym_10288 B := Nat.succ_le_of_lt (by unfold aux_sym_10288; positivity)
  have h_step_29619 : ∀ e, e ≤ aux_sym_10817 ν A D n e := aux_le_lem_6533 hyp.le hA hD n
  have h_step_6005 : Monotone (aux_sym_10817 ν A D n) := aux_mono_lem_95 hyp.mono A D n
  have hfm : Monotone (aux_sym_3610 ν A B D n) := fun a b hab => Nat.pow_le_pow_left (h_step_6005 hab) _
  have hfl : ∀ x, x ≤ aux_sym_3610 ν A B D n x := fun x =>
    (h_step_29619 x).trans (Nat.le_self_pow (by omega) _)
  have hg : (fun e => aux_sym_3610 ν A B D n e ^ 2 ^ (n + 5)) = aux_sym_3818 ν A B D n := by
    funext e
    show (aux_sym_10817 ν A D n e ^ (32 * aux_sym_10288 B)) ^ 2 ^ (n + 5) = aux_sym_10817 ν A D n e ^ (aux_sym_10288 B * 2 ^ (n + 10))
    have hex : 32 * aux_sym_10288 B * 2 ^ (n + 5) = aux_sym_10288 B * 2 ^ (n + 10) := by
      rw [pow_add 2 n 10, pow_add 2 n 5]; ring
    rw [← pow_mul, hex]
  have h_step_24550 : ∀ x, x ≤ aux_sym_3818 ν A B D n x := fun x => by
    show x ≤ aux_sym_10817 ν A D n x ^ (aux_sym_10288 B * 2 ^ (n + 10))
    exact (h_step_29619 x).trans (Nat.le_self_pow (Nat.mul_pos (by omega) (by positivity)).ne' _)
  have hsep : ∀ e q', δ ≤ e → q'.IsPrime → mvpolyComplexDef_10 (K : Set ℂ) e q' →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ aux_sym_3610 ν A B D n e ∧
        (∀ F ∈ Fs, aux_sym_7508 (K : Set ℂ) (aux_sym_3610 ν A B D n e) Finset.univ F ∧ F ∉ q') ∧
          ∀ q ∈ {q | aux_sym_4123 aux_sym_3781 p q}, q' < q → ∃ F ∈ Fs, F ∈ q := by
    intro e q' he hq' aux_sym_8921
    have h_step_31249 : 2 ≤ aux_sym_10817 ν A D n e := (h_step_36317.trans he).trans (h_step_29619 e)
    have hW : aux_sym_10817 ν A D n e ≤ aux_sym_10817 ν A D n e ^ (2 * aux_sym_10288 B) := Nat.le_self_pow (by omega) _
    set V := aux_sym_10817 ν A D n e with h_step_49860
    set W := V ^ (2 * aux_sym_10288 B) with h_step_33335
    have hX : aux_sym_7894 ν A B D n e = W := rfl
    have hfe : aux_sym_3610 ν A B D n e = V ^ (32 * aux_sym_10288 B) := rfl
    have h_step_5399 : W ^ 16 ≤ aux_sym_3610 ν A B D n e := by
      rw [hfe, h_step_33335, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h_step_28138 : 2 ≤ W := h_step_31249.trans hW
    let T : Finset (MvPolynomial (Fin n) ℂ) :=
      (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).image
        (fun x : Fin n × Fin n × ℕ => aux_sym_6220 x.1 x.2.1 (aux_sym_3475 phi x.2.2))
    refine ⟨(insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q'), ?_, ?_, ?_⟩
    ·
      have hn : n ≤ W := h_step_2858.trans (he.trans ((h_step_29619 e).trans hW))
      calc ((insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q')).card
          ≤ (insert (gen (K : Set ℂ) δ p q') T).card := Finset.card_filter_le _ _
        _ ≤ T.card + 1 := Finset.card_insert_le _ _
        _ ≤ n * (n * (W + 1)) + 1 := by
          have h : T.card ≤ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).card := Finset.card_image_le
          simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range] at h
          omega
        _ ≤ W * (W * (W + 1)) + 1 := by gcongr
        _ ≤ W ^ 16 := by
          have h3 : W * (W * (W + 1)) + 1 ≤ W ^ 4 := by
            have a1 : 2 * W ^ 3 ≤ W * W ^ 3 := Nat.mul_le_mul_right _ h_step_28138
            have a2 : 2 * W ^ 2 ≤ W * W ^ 2 := Nat.mul_le_mul_right _ h_step_28138
            have a3 : 2 * W ≤ W * W := Nat.mul_le_mul_right _ h_step_28138
            have e1 : W * W ^ 3 = W ^ 4 := by ring
            have e2 : W * W ^ 2 = W ^ 3 := by ring
            have aux_sym_7858 : W * (W * (W + 1)) = W ^ 3 + W * W := by ring
            have aux_sym_755 : W * W = W ^ 2 := by ring
            rw [aux_sym_7858]; rw [e1] at a1; rw [e2] at a2; rw [aux_sym_755] at a3 ⊢
            omega
          exact h3.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
        _ ≤ aux_sym_3610 ν A B D n e := h_step_5399
    · intro F hF
      rw [Finset.mem_filter] at hF
      obtain ⟨hF, hnq⟩ := hF
      have aux_sym_8036 : F ≠ 0 := fun h0 => hnq (h0 ▸ q'.zero_mem)
      rcases Finset.mem_insert.1 hF with rfl | hT
      · obtain ⟨-, hd, hc⟩ := aux_lem_20550 (K : Set ℂ) δ p q' hnq
        refine ⟨⟨aux_sym_8036, hd.trans (he.trans (hfl e)), Finset.subset_univ _, hc⟩, hnq⟩
      · obtain ⟨⟨i, k', N⟩, hmem, rfl⟩ := Finset.mem_image.1 hT
        have hN : N ≤ W := by
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hmem
          omega
        refine ⟨⟨aux_sym_8036, ?_, Finset.subset_univ _, complex_coeff_mem_of_intermediate_field_lem K i k' _⟩, hnq⟩
        calc (aux_sym_6220 i k' (aux_sym_3475 phi N)).totalDegree ≤ 2 * N ^ 4 := (mvpoly_le_lem_349 _ _ _).trans (mvpoly_le_lem_294 phi N)
          _ ≤ 2 * W ^ 4 := by gcongr
          _ ≤ W ^ 16 := by
            have h5 : 2 * W ^ 4 ≤ W ^ 5 := by
              rw [pow_succ, mul_comm 2]; exact Nat.mul_le_mul_left _ h_step_28138
            exact h5.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
          _ ≤ aux_sym_3610 ν A B D n e := h_step_5399
    · intro q hq hlt
      have h_step_49821 : aux_sym_4123 aux_sym_3781 p q := hq
      unfold aux_sym_4123 at h_step_49821
      obtain ⟨hqp, hpq, h_step_45595⟩ := h_step_49821
      by_cases hpq' : p ≤ q'
      · have hd := h_step_45595 q' hq' hpq' hlt
        obtain ⟨i, k', N, hN, aux_sym_3246, hnot⟩ :=
          aux_sym_9003 A B ν n e D K q' q hyp hFG (h_step_36317.trans he) hq' hqp hlt.le aux_sym_8921 hd
        have hN1 : 1 ≤ N := by
          by_contra h0
          obtain ⟨y, hy⟩ := aux_lem_24751 hqp
          obtain ⟨τ, τ', h1, -, -⟩ := aux_sym_3246 y hy
          have h2 : (0 : ℝ) < (τ' : ℂ).im := τ'.2
          rw [h1, show N = 0 by omega] at h2
          simp at h2
        have hspec := (mvpoly_complex_iff_lem_6 phi hN1).2
        refine ⟨aux_sym_6220 i k' (aux_sym_3475 phi N), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, k', N), ?_, rfl⟩), ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
            rw [← hX]; omega
          · intro hmem
            apply hnot
            intro y hy
            rw [← hspec, ← aeval_eq_of_mvpoly_complex_lem_11]
            exact hy _ hmem
        · exact aux_lem_28347 hqp _ fun y hy => by rw [aeval_eq_of_mvpoly_complex_lem_11, hspec]; exact aux_sym_3246 y hy
      · have hx : ∃ F : MvPolynomial (Fin n) ℂ,
            (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (K : Set ℂ)) ∧ F ∉ q' := by
          by_contra aux_sym_8036
          push Not at aux_sym_8036
          apply hpq'
          unfold complexDef_231 at h_step_26491
          rw [h_step_26491]
          exact (Ideal.radical_mono (Ideal.span_le.2 fun F hF => aux_sym_8036 F hF)).trans hq'.radical.le
        obtain ⟨hg1, hg2⟩ := aux_lem_28218 (K : Set ℂ) δ p q' hx
        exact ⟨gen (K : Set ℂ) δ p q', Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hg2⟩, hpq hg1⟩
  obtain ⟨hfin, hcard, aux_sym_8921⟩ := tree n δ K (aux_sym_3610 ν A B D n) {q | aux_sym_4123 aux_sym_3781 p q} h_step_2858 h_step_36317 hfm hfl
    (fun q hq => by have h_step_49821 : aux_sym_4123 aux_sym_3781 p q := hq; unfold aux_sym_4123 at h_step_49821; exact h_step_49821.1) hsep
  rw [hg] at hcard aux_sym_8921
  set u := (aux_sym_3818 ν A B D n)^[n + 1] δ with hu
  have h_step_29665 : δ ≤ u := aux_le_lem_6277 h_step_24550 δ (n + 1)
  have hu1 : 1 ≤ u := by omega
  have hω : (aux_sym_3818 ν A B D n)^[n + 2] δ = aux_sym_3818 ν A B D n u := Function.iterate_succ_apply' _ _ _
  have h_step_22935 : 1 ≤ aux_sym_10817 ν A D n u := hu1.trans (h_step_29619 u)
  have h_step_13830 : aux_sym_3818 ν A B D n u = aux_sym_10817 ν A D n u ^ (aux_sym_10288 B * 2 ^ (n + 10)) := rfl
  have hb1 : u ^ (n + 1) ^ 2 ≤ aux_sym_3818 ν A B D n u := by
    rw [h_step_13830]
    calc u ^ (n + 1) ^ 2 ≤ aux_sym_10817 ν A D n u ^ (n + 1) ^ 2 := Nat.pow_le_pow_left (h_step_29619 u) _
      _ ≤ aux_sym_10817 ν A D n u ^ (aux_sym_10288 B * 2 ^ (n + 10)) := Nat.pow_le_pow_right h_step_22935
          ((aux_le_lem_4 n).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hb2 : (2 * A * D * u) ^ aux_sym_10288 B ≤ aux_sym_3818 ν A B D n u := by
    rw [h_step_13830]
    have h1 : 2 * A * D * u ≤ aux_sym_10817 ν A D n u := by
      unfold aux_sym_10817
      have hu' : u ≤ ν (u ^ ex n ^ (n + 1)) := (Nat.le_self_pow (aux_ne_zero_lem_866 n) u).trans (hyp.le _)
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hu'
    calc (2 * A * D * u) ^ aux_sym_10288 B ≤ aux_sym_10817 ν A D n u ^ aux_sym_10288 B := Nat.pow_le_pow_left h1 _
      _ ≤ aux_sym_10817 ν A D n u ^ (aux_sym_10288 B * 2 ^ (n + 10)) := Nat.pow_le_pow_right h_step_22935
          (Nat.le_mul_of_pos_right _ (by positivity))
  rw [hω]
  unfold AuxNs1384
  refine ⟨hfin, hcard.trans hb1, fun q hq => ?_⟩
  have h_step_49821 : aux_sym_4123 aux_sym_3781 p q := hq
  have hqp : q.IsPrime := by unfold aux_sym_4123 at h_step_49821; exact h_step_49821.1
  have h_step_49406 := aux_sym_8921 q h_step_49821
  obtain ⟨aux_sym_7610, aux_sym_3024⟩ := aux_sym_9851 A B n u D K q hA hyp.abc hFG hu1 hqp h_step_49406
  exact ⟨of_mvpoly_ideal_lem_37 h_step_49406 ((h_step_24550 u)), fun i c hc hx => of_complex_lem_176 (aux_sym_7610 i c hc hx) (by exact_mod_cast hb2),
    fun i k N h1 h2 => (aux_sym_3024 i k N h1 h2).trans hb2⟩

end AuxNs3786
