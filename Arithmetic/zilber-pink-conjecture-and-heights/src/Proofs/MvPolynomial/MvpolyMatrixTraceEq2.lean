import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace AuxNs2023

private theorem aux_eq_lem_3687 (hL2 : AuxNs459) (γ δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (γ * δ).1 τ = aux_sym_47 γ.1 (aux_sym_47 δ.1 τ) ∧ aux_sym_47 δ.1 τ ∈ aux_sym_5808 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : aux_sym_345 (γ * δ).1 = aux_sym_345 γ.1 * aux_sym_345 δ.1 := by
    ext i j
    simp [aux_sym_345, Matrix.mul_apply]
  obtain ⟨h_step_353, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact h_step_353⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

private theorem aux_eq_lem_463 (hL2 : AuxNs459) (τ : aux_sym_3628 g) : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  have aux_sym_3753 : aux_sym_345 (1 : aux_sym_5458 g).1 = 1 := by
    ext i j
    simp [aux_sym_345, Matrix.one_apply]
  rw [(hL2 g).1, aux_sym_3753, ((hL2 g).2.2.1 τ).1]

private theorem aux_eq_lem_11418 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ⁻¹.1 (aux_sym_47 γ.1 τ) = τ := by
  rw [← (aux_eq_lem_3687 hL2 _ _ hτ).1, inv_mul_cancel, aux_eq_lem_463 hL2]

private theorem aux_eq_lem_6833 (hL2 : AuxNs459) {M : ℕ} {V : Set (aux_sym_3628 g)} (hV : aux_sym_223 (complexDef_327 M) V)
    (hinv : aux_sym_1032 (aux_sym_472 g M) V = V) (γ h : aux_sym_5458 g) (hh : h ∈ aux_sym_472 g M) :
    aux_sym_47 (γ * h).1 '' V = aux_sym_47 γ.1 '' V := by
  have hVs : V ⊆ aux_sym_5808 g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ aux_sym_472 g M, ∀ τ ∈ V, aux_sym_47 k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨aux_sym_47 h.1 τ, hmem h hh τ hτ, ((aux_eq_lem_3687 hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨aux_sym_47 h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (aux_eq_lem_3687 hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

private theorem aux_eq_lem_11103 (hL2 : AuxNs459) (aux_sym_9280 : aux_sym_11004) (γ : aux_sym_5458 g) {p : aux_sym_3628 g} (hp : p ∈ aux_sym_5808 g)
    {𝔥 : Lie g} {N : ℕ} (hA : aux_sym_7570 𝔥 p) (h_step_23904 : aux_sym_5355 𝔥 p = sd p) (hD : AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N) :
    ∃ h_step_36266 : Lie g, aux_sym_7570 h_step_36266 (aux_sym_47 γ.1 p) ∧ aux_sym_5355 h_step_36266 (aux_sym_47 γ.1 p) = sd (aux_sym_47 γ.1 p) ∧ AuxNs313 (h_step_36266 : Set (AuxNs196 g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, aux_sym_2202, h_step_12352⟩ := aux_sym_9280 g _ hα
  obtain ⟨h_step_36266, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := h_step_12352 𝔥 h_step_36266 h'
  obtain ⟨-, -, hadm, -, h_step_41197⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨h_step_36266, hadm hA, by rw [h_step_41197, h_step_23904, (aux_sym_2202 p hp).2.1], hden γ rfl N hD⟩

private theorem aux_lem_13846 (hL2 : AuxNs459) (aux_sym_9280 : aux_sym_11004) (γ : aux_sym_5458 g) {p : aux_sym_3628 g} (hp : p ∈ aux_sym_5808 g) :
    sd (aux_sym_47 γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((aux_sym_9280 g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

private theorem eq_of_complex_lem_501 (aux_sym_9456 : aux_sym_10759) (aux_sym_7102 : AuxNs5361) (h_step_21490 : aux_sym_5844) {𝔥 : Lie g} {N : ℕ} {v : aux_decl_822 g ℤ}
    {p q : aux_sym_3628 g} (hA : aux_sym_7570 𝔥 p) (h_step_23904 : aux_sym_5355 𝔥 p = sd p) (aux_sym_6589 : AuxNs244 𝔥 N v) (hq : q ∈ aux_sym_5808 g)
    (hk : AuxNs5301 (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : aux_sym_7570 𝔥 q ∧ aux_sym_5355 𝔥 q = sd q := by
  obtain ⟨h_step_28412, hdom, hdn, hda, -⟩ := (aux_sym_7102 g p).2.1 𝔥 hA
  have hnq : aux_sym_5787 𝔥 q := (h_step_21490 g 𝔥 N v p h_step_28412 aux_sym_6589 q hq).1 hk
  have h_step_49406 : q ∈ aux_sym_108 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 h_step_49406, ?_⟩
  rw [((aux_sym_9456 g 𝔥 p h_step_28412).2.1 q (hdom ▸ h_step_49406)).2.2, h_step_23904, hs]

private theorem aux_lem_20990 (aux_sym_7102 : AuxNs5361) (h_step_21490 : aux_sym_5844) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, AuxNs143 c τ → aux_sym_5787 𝔩 τ →
      AuxNs313 (𝔩 : Set (AuxNs196 g ℚ)) N → ∃ v : aux_decl_822 g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : AuxNs196 g ℤ, aux_sym_345 (aux_sym_387 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • aux_sym_345 A - aux_sym_345 (aux_sym_387 v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : aux_sym_3628 g} (hτ : AuxNs143 c τ) {𝔥 : Lie g} {N : ℕ} (h_step_38920 : N ≤ T)
    (hA : aux_sym_7570 𝔥 τ) (hD : AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N) :
    ∃ v : aux_decl_822 g ℤ, AuxNs244 𝔥 N v ∧ AuxNs5301 (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have h_step_28412 : aux_sym_5787 𝔥 τ := ((aux_sym_7102 g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, aux_sym_6589⟩ := hC 𝔥 τ N hτ h_step_28412 hD
  have hp : AuxNs244 𝔥 N v := ⟨hD.1, aux_sym_6589⟩
  refine ⟨v, hp, (h_step_21490 g 𝔥 N v τ h_step_28412 hp τ hA.1).2 h_step_28412, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast h_step_38920
  have aux_sym_6804 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

end AuxNs2023

end aux_sym_9078

theorem aux_sym_9078.AuxNs2023.aux_decl_555 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5361 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.aux_sym_5844 → aux_sym_9078.auxDef_1901 → aux_sym_9078.aux_sym_10 → aux_sym_9078.auxDef_4846 → aux_sym_9078.aux_sym_1183 → aux_sym_9078.aux_sym_6445 → aux_sym_9078.aux_sym_3388 := by
  intro hL2 aux_sym_9456 aux_sym_7102 aux_sym_9280 h_step_21490 aux_sym_6051 hA2 h_step_8688 aux_sym_10464 aux_sym_9278 g M 𝒯 c hl h_step_109 hc h_step_23599 h_step_40890 V hV ε hε
  classical
  obtain ⟨hstab, -, hfin, -, hclosed, h_step_9405, -, -⟩ := hA2 g M 𝒯 hl
  have hVs : V ⊆ aux_sym_5808 g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := aux_sym_5458 g ⧸ aux_sym_472 g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have hε2 : 0 < ε / 2 := half_pos hε
  choose AuxStruct232 h_step_37224 using fun x : Q => h_step_40890 (aux_sym_47 (Quotient.out x).1 '' V) (ε / 2) (hclosed _ V hV) hε2
  obtain ⟨aux_sym_2308, hCS⟩ := aux_sym_6051 g c hc
  set K : ℝ := max aux_sym_2308 1 with h_step_23840
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  set B : ℝ := ∑ x, max (AuxStruct232 x) 0 with h_step_18648
  refine ⟨(Fintype.card Q : ℝ) * B * K ^ (ε / 2), ?_⟩
  intro r T S hT hS aux_sym_5649 hcard
  have hγ : ∀ τ, ∃ γ : aux_sym_5458 g, τ ∈ aux_sym_5808 g → AuxNs143 c (aux_sym_47 γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ aux_sym_5808 g
    · obtain ⟨γ, hγ⟩ := h_step_23599 τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose h_step_41188 h_step_10513 using hγ
  let cls : aux_sym_3628 g → Q := fun p => (h_step_41188 p : Q)
  have hout : ∀ p, aux_sym_47 (Quotient.out (cls p)).1 '' V = aux_sym_47 (h_step_41188 p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (aux_sym_472 g M) (h_step_41188 p)
    change aux_sym_47 (Quotient.out (QuotientGroup.mk (h_step_41188 p) : Q)).1 '' V = _
    rw [hh]
    exact AuxNs2023.aux_eq_lem_6833 hL2 hV (h_step_9405 V hV) _ _ h.2
  have h_step_19766 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have aux_sym_5406 : ((T : ℝ) ^ ε) = ((T : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S)
    (t := Finset.univ) (f := cls) (b := B * K ^ (ε / 2) * (T : ℝ) ^ ε) (fun _ _ => Finset.mem_univ _) (by
      rw [nsmul_eq_mul, Finset.card_univ]
      calc _ = (Fintype.card Q : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε := by ring
        _ < _ := hcard)
  set aux_sym_8053 := S.filter fun p => cls p = x with h_step_15048
  have h_step_983 : ∀ p ∈ aux_sym_8053, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have h_step_6957 : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, aux_sym_7570 𝔥 (aux_sym_47 (h_step_41188 p).1 p) ∧
      aux_sym_5355 𝔥 (aux_sym_47 (h_step_41188 p).1 p) = sd (aux_sym_47 (h_step_41188 p).1 p) ∧ AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, h_step_38920, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (h_step_8688 g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, h_step_23904, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨h_step_36266, h'⟩ := AuxNs2023.aux_eq_lem_11103 hL2 aux_sym_9280 (h_step_41188 p) hps hA h_step_23904 hD
    exact ⟨h_step_36266, N, h_step_38920, h'⟩
  have aux_sym_6589 : ∀ τ : aux_sym_3628 g, ∃ v : aux_decl_822 g ℤ, (∃ p ∈ S, τ = aux_sym_47 (h_step_41188 p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      aux_sym_7570 𝔥 τ ∧ aux_sym_5355 𝔥 τ = sd τ ∧ AuxNs244 𝔥 N v ∧ AuxNs5301 (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = aux_sym_47 (h_step_41188 p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, h_step_38920, hA, h_step_23904, hD⟩ := h_step_6957 p hp
      obtain ⟨v, hv1, aux_sym_3543, h_step_38136⟩ := AuxNs2023.aux_lem_20990 aux_sym_7102 h_step_21490 hCS (le_max_left _ _) hK0
        (h_step_10513 p (hVs (hS p hp).1)) h_step_38920 hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, h_step_23904, hv1, aux_sym_3543, h_step_38136⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose aux_sym_4658 hvf using aux_sym_6589
  set S' := aux_sym_8053.image fun p => aux_sym_47 (h_step_41188 p).1 p with hS'
  have hinj : Set.InjOn (fun p => aux_sym_47 (h_step_41188 p).1 p) aux_sym_8053 := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := h_step_983 p hp
    obtain ⟨h_step_32101, h_step_14307⟩ := h_step_983 q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q h_step_32101).1
    have aux_sym_446 : ((h_step_41188 p)⁻¹ * h_step_41188 q) ∈ aux_sym_472 g M := QuotientGroup.eq.1 (hpx.trans h_step_14307.symm)
    have hpq' : p = aux_sym_47 ((h_step_41188 p)⁻¹ * h_step_41188 q).1 q := by
      rw [(AuxNs2023.aux_eq_lem_3687 hL2 _ _ hqs).1, ← show aux_sym_47 (h_step_41188 p).1 p = aux_sym_47 (h_step_41188 q).1 q from hpq,
        AuxNs2023.aux_eq_lem_11418 hL2 _ hps]
    have := (hstab _).1 aux_sym_446 q hqs
    rw [← hpq'] at this
    exact (aux_sym_5649 q h_step_32101 p hpS this).symm
  have h_step_24709 : S'.card = aux_sym_8053.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, h_step_35866, h_step_50921, h_step_31128, hw0, hrk, h_step_34913⟩ := h_step_37224 x (K * (T : ℝ) ^ 2) S' aux_sym_4658
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := h_step_983 p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, h_step_10513 p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [h_step_24709]
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← aux_sym_5406]
      have h1 : AuxStruct232 x ≤ B := (le_max_left _ _).trans
        (Finset.single_le_sum (f := fun y => max (AuxStruct232 y) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ x))
      have h2 : 0 ≤ K ^ (ε / 2) * (T : ℝ) ^ ε := by positivity
      nlinarith)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨h_step_32101, h_step_14307⟩ := h_step_983 q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨h_step_34278, -⟩ := h_step_983 q' hq'
  have hqs := hVs (hS q h_step_32101).1
  obtain ⟨𝔥, N, hA, h_step_23904, h_step_23906, -, -⟩ := hvf _ ⟨q', h_step_34278, rfl⟩
  have aux_sym_6142 : AuxNs5301 ((aux_sym_4658 (aux_sym_47 (h_step_41188 q').1 q')).map (Int.cast : ℤ → ℂ)) (aux_sym_47 (h_step_41188 q).1 q) := by
    have := (h_step_34913 0 (Metric.mem_ball_self one_pos)).2
    rwa [h_step_31128, hw0] at this
  have aux_sym_4289 : sd (aux_sym_47 (h_step_41188 q).1 q) = sd (aux_sym_47 (h_step_41188 q').1 q') := by
    rw [AuxNs2023.aux_lem_13846 hL2 aux_sym_9280 _ hqs, AuxNs2023.aux_lem_13846 hL2 aux_sym_9280 _ (hVs (hS q' h_step_34278).1), (h_step_6957 q h_step_32101).1,
      (h_step_6957 q' h_step_34278).1]
  obtain ⟨hA₁, h_step_43062⟩ := AuxNs2023.eq_of_complex_lem_501 aux_sym_9456 aux_sym_7102 h_step_21490 hA h_step_23904 h_step_23906
    (AuxNs2023.aux_eq_lem_3687 hL2 1 (h_step_41188 q) hqs).2 aux_sym_6142 aux_sym_4289
  have hA₀ : aux_sym_7570 𝔥 (τ 0) := by rw [h_step_31128]; exact hA₁
  have h_step_20884 : aux_sym_5355 𝔥 (τ 0) = sd (τ 0) := by rw [h_step_31128]; exact h_step_43062
  have aux_sym_5952 := aux_sym_10464 g M 𝒯 hl h_step_109 (aux_sym_47 (Quotient.out x).1 '' V) 𝔥 N (aux_sym_4658 (aux_sym_47 (h_step_41188 q').1 q')) τ w
    (hclosed _ V hV) h_step_35866 h_step_50921 hrk hw0 h_step_23906 hA₀ h_step_20884 h_step_34913
  have hVx : aux_sym_47 (Quotient.out x).1 '' V = aux_sym_47 (h_step_41188 q).1 '' V := by rw [← h_step_14307]; exact hout q
  rw [h_step_31128, hVx] at aux_sym_5952
  exact ⟨q, h_step_32101, aux_sym_9278 g M 𝒯 hl (h_step_41188 q) V q hVs hqs aux_sym_5952⟩
