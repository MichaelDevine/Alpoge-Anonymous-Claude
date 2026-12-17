import Mathlib
import Proofs.Weierstrass.WeierstrassPolyRingHomEq
import Proofs.Matrix.MatrixDetSubmodule5
import Proofs.Weierstrass.WeierstrassMatrixSubmoduleNeZero
import Proofs.Weierstrass.WeierstrassPolyMatrix2
import Proofs.Polynomial.PolyMatrixSubmodule2
import Proofs.Polynomial.PolyMatrixDetEqZero
import Proofs.Weierstrass.WeierstrassPolyMatrixIff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.G.AuxNs818

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem of_complex_lem_535 (l : ℂ) : (aux_sym_8266.aux_sym_7379 l).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 l).Δ =
    256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) := by
  have h4 : (aux_sym_8266.aux_sym_7379 l).c₄ = 16 * (l ^ 2 - l + 1) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, aux_sym_8266.aux_sym_7379, aux_sym_8266.aux_decl_67]
    ring
  have hD : (aux_sym_8266.aux_sym_7379 l).Δ = 16 * (l ^ 2 * (l - 1) ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, aux_sym_8266.aux_sym_7379, aux_sym_8266.aux_decl_67]
    ring
  rw [h4, hD, mul_pow, show (16 : ℂ) ^ 3 = 16 * 256 by norm_num, mul_assoc,
    mul_div_mul_left _ _ (by norm_num : (16 : ℂ) ≠ 0)]

theorem aux_lem_12229 (x : ℂ) : ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (aux_sym_8266.aux_sym_7379 l).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 l).Δ = x := by
  have aux_sym_8921 : (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]).degree = 6 := by
    compute_degree!
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root
    (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]) (by rw [aux_sym_8921]; decide)
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) := by
    have := hl.eq_zero
    simp at this
    linear_combination this
  have h_step_17229 : l ≠ 0 := by
    rintro rfl
    norm_num at he
  have aux_sym_2961 : l ≠ 1 := by
    rintro rfl
    norm_num at he
  refine ⟨l, h_step_17229, aux_sym_2961, ?_⟩
  rw [of_complex_lem_535, he, mul_div_assoc, div_self (mul_ne_zero (pow_ne_zero _ h_step_17229)
    (pow_ne_zero _ (sub_ne_zero.mpr aux_sym_2961))), mul_one]

theorem eq_of_ring_hom_complex_lem_19 (σ : ℂ →+* ℂ) (l : ℂ) :
    (aux_sym_8266.aux_sym_7379 (σ l)).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 (σ l)).Δ = σ ((aux_sym_8266.aux_sym_7379 l).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 l).Δ) := by
  rw [of_complex_lem_535, of_complex_lem_535]
  simp [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat]

theorem eq_of_ring_hom_complex_lem_92 (σ : ℂ →+* ℂ) (L' L'' : PeriodPair) (h2 : L''.g₂ = σ L'.g₂)
    (h3 : L''.g₃ = σ L'.g₃) : aux_sym_1422.P.aux_sym_3518 L'' = σ (aux_sym_1422.P.aux_sym_3518 L') := by
  unfold aux_sym_1422.P.aux_sym_3518
  rw [h2, h3]
  simp [map_div₀, map_mul, map_pow, map_sub, map_ofNat]

theorem aux_eq_lem_8270 (L L' : PeriodPair) (h : L.lattice = L'.lattice) : aux_sym_1422.P.aux_sym_3518 L = aux_sym_1422.P.aux_sym_3518 L' := by
  obtain ⟨a, b⟩ := aux_sym_1422.J.AuxNs2599.aux_eq_lem_2826 L L' h
  unfold aux_sym_1422.P.aux_sym_3518
  rw [a, b]

theorem eq_of_complex_lem_715 (a b : ℂ) (h : 0 < (b / a).im) :
    aux_sym_1422.P.aux_sym_3518 (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 a b h) = aux_sym_5590 (b / a) :=
  aux_sym_1422.J.aux_lem_24236.1 _ h

theorem aux_lem_13086 (l : ℂ) (L : PeriodPair) (hc : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l) (z : ℂ)
    (k : ℕ) : (k : ℂ) * z ∈ L.lattice ↔ k • complexDef_307 L l z = 0 := by
  obtain ⟨aux_sym_1264, aux_sym_5181, -⟩ := aux_sym_8266.aux_sym_6392.AuxNs5462.complex_iff_lem_27 l L hc
  have e : complexDef_307 L l ((k : ℂ) * z) = k • complexDef_307 L l z := by
    have := map_nsmul (aux_sym_8266.aux_sym_6392.AuxNs5462.auxDef_6574 l L aux_sym_1264) k z
    rw [nsmul_eq_mul] at this
    exact this
  rw [← e]
  exact (aux_sym_5181 _).symm

theorem aux_ne_zero_lem_576 (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) : L.ω₁ ≠ 0 := by
  intro h0
  rw [h0, div_zero, Complex.zero_im] at h
  exact lt_irrefl _ h

theorem of_complex_lem_478 (l : ℂ) (aux_sym_899 L'' : PeriodPair) (hc : aux_sym_8266.aux_sym_6392.aux_sym_1134 aux_sym_899 (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l)
    (h_step_23599 : aux_sym_8266.aux_sym_6392.AuxNs143 aux_sym_899) (w : ℂ) (hA : complexDef_321 aux_sym_899 L'' w) (N : ℕ) (hN : 0 < N)
    (h_step_12667 : (N : ℂ) * w ∈ aux_sym_899.lattice) (aux_sym_2099 : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ aux_sym_899.lattice → N ≤ k) :
    complexDef_349 N (aux_sym_1422.P.aux_sym_3518 aux_sym_899) (aux_sym_1422.P.aux_sym_3518 L'') := by
  obtain ⟨P, hP, h_step_16118⟩ := aux_sym_8266.aux_sym_6392.aux_lem_9459 L''
  have hsub : aux_sym_899.lattice ≤ P.lattice := by
    rw [hP]
    intro z hz
    exact (hA z).2 ⟨0, by simpa using hz⟩
  obtain ⟨m0, n0, e0⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨1, 0, by simp⟩ : aux_sym_899.ω₁ ∈ aux_sym_899.lattice))
  obtain ⟨m1, n1, e1⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨0, 1, by simp⟩ : aux_sym_899.ω₂ ∈ aux_sym_899.lattice))
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![m0, n0; m1, n1] with h_step_20107
  have h0 : aux_sym_899.ω₁ = (M 0 0 : ℂ) * P.ω₁ + (M 0 1 : ℂ) * P.ω₂ := by simpa [M] using e0.symm
  have h1 : aux_sym_899.ω₂ = (M 1 0 : ℂ) * P.ω₁ + (M 1 1 : ℂ) * P.ω₂ := by simpa [M] using e1.symm
  have h_step_26621 := aux_sym_8266.aux_sym_6392.aux_lem_3737 l aux_sym_899 P M hc h0 h1
  have h_step_5657 : aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_26 aux_sym_899 P (aux_sym_8266.aux_decl_67 l) (aux_sym_8266.aux_sym_7379 l) = aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_26 aux_sym_899 L'' (aux_sym_8266.aux_decl_67 l) (aux_sym_8266.aux_sym_7379 l) := by
    simp only [aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_26, hP]
  rw [h_step_5657, eq_of_complex_lem_421 l aux_sym_899 L'' hc w hA, aux_sym_8266.aux_sym_61, Nat.card_zmultiples] at h_step_26621
  have hao : addOrderOf (complexDef_307 aux_sym_899 l w) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(aux_lem_13086 l aux_sym_899 hc w N).1 h_step_12667, fun m hm hm0 h => ?_⟩
    exact absurd (aux_sym_2099 m hm0 ((aux_lem_13086 l aux_sym_899 hc w m).2 h)) (not_le.2 hm)
  rw [hao] at h_step_26621
  have hwP : w ∈ P.lattice := by
    rw [hP]
    exact (hA w).2 ⟨1, by simp⟩
  have hprim := aux_sym_8266.aux_sym_6392.aux_lem_29106 aux_sym_899 P M h0 h1 ⟨w, hwP, fun k hk h_step_20801 => h_step_26621 ▸ aux_sym_2099 k hk h_step_20801⟩
  have hP1 := aux_ne_zero_lem_576 P h_step_16118.1
  have aux_sym_9303 := aux_ne_zero_lem_576 aux_sym_899 h_step_23599.1
  set z := aux_sym_899.ω₂ / aux_sym_899.ω₁ with h_step_4499
  set z' := P.ω₂ / P.ω₁ with h_step_34876
  have hz : z * aux_sym_899.ω₁ = aux_sym_899.ω₂ := div_mul_cancel₀ _ aux_sym_9303
  have hz' : z' * P.ω₁ = P.ω₂ := div_mul_cancel₀ _ hP1
  have key : z * ((m0 : ℂ) + n0 * z') = m1 + n1 * z' := by
    apply mul_left_cancel₀ hP1
    linear_combination hz + z * e0 - e1 + (z * n0 - n1) * hz'
  have aux_sym_8919 := congrArg Complex.re key
  have aux_sym_6739 := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at aux_sym_8919 aux_sym_6739
  have h_step_32960 : M.det = m0 * n1 - n0 * m1 := by simp [M, Matrix.det_fin_two_of]
  have hS : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im =
      z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by
    push_cast
    linear_combination (-((m0 : ℝ) + n0 * z'.re)) * aux_sym_6739 + ((n0 : ℝ) * z'.im) * aux_sym_8919
  have hpos : 0 < M.det := by
    have aux_sym_8036 : M.det ≠ 0 := by
      intro h
      rw [h] at h_step_26621
      simp at h_step_26621
      omega
    have aux_sym_6589 : 0 < z'.im := h_step_16118.1
    have hb : 0 < z.im := h_step_23599.1
    have hnn : (0 : ℝ) ≤ ((m0 * n1 - n0 * m1 : ℤ) : ℝ) := by
      by_contra hlt
      push Not at hlt
      have : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im < 0 := mul_neg_of_neg_of_pos hlt aux_sym_6589
      rw [hS] at this
      have : 0 ≤ z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by positivity
      linarith
    rw [h_step_32960] at aux_sym_8036 ⊢
    have : (0 : ℤ) ≤ m0 * n1 - n0 * m1 := by exact_mod_cast hnn
    omega
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![n1, m1; n0, m0] with h_step_45057
  have h_step_43954 : g.det = M.det := by
    rw [h_step_32960]
    simp [g, Matrix.det_fin_two_of]
    ring
  have h_step_7053 : matrixDetComplexDef_46 g z' z := by
    refine ⟨h_step_43954 ▸ hpos, ?_⟩
    exact (by linear_combination (-1 : ℂ) * key :
      ((n1 : ℤ) : ℂ) * z' + ((m1 : ℤ) : ℂ) = z * (((n0 : ℤ) : ℂ) * z' + ((m0 : ℤ) : ℂ)))
  have hR := aux_sym_1422.J.aux_lem_18782 g z' z h_step_16118.1 h_step_7053
  have hcont : aux_sym_1422.J.aux_decl_22 g = 1 := by
    apply hprim
    have dA : ((aux_sym_1422.J.aux_decl_22 g : ℕ) : ℤ) ∣ (((g 0 0).gcd (g 0 1) : ℕ) : ℤ) := Int.gcd_dvd_left _ _
    have h_step_10505 : ((aux_sym_1422.J.aux_decl_22 g : ℕ) : ℤ) ∣ (((g 1 0).gcd (g 1 1) : ℕ) : ℤ) := Int.gcd_dvd_right _ _
    have h_step_39796 := dA.trans (Int.gcd_dvd_left (g 0 0) (g 0 1))
    have h_step_52790 := dA.trans (Int.gcd_dvd_right (g 0 0) (g 0 1))
    have h_step_28555 := h_step_10505.trans (Int.gcd_dvd_left (g 1 0) (g 1 1))
    have h_step_54587 := h_step_10505.trans (Int.gcd_dvd_right (g 1 0) (g 1 1))
    intro i j
    fin_cases i <;> fin_cases j
    · exact h_step_54587
    · exact h_step_28555
    · exact h_step_52790
    · exact h_step_39796
  have hN' : (g.det / ((aux_sym_1422.J.aux_decl_22 g : ℕ) : ℤ) ^ 2).toNat = N := by
    rw [hcont, h_step_43954]
    simp only [Nat.cast_one, one_pow, Int.ediv_one]
    omega
  rw [hN'] at hR
  rw [aux_sym_1422.J.aux_lem_24236.1 aux_sym_899 h_step_23599.1, ← aux_eq_lem_8270 P L'' hP, aux_sym_1422.J.aux_lem_24236.1 P h_step_16118.1]
  exact aux_sym_1422.J.aux_lem_25185 _ _ _ hR

theorem aux_lem_10280 (hTR : aux_sym_1422.G.auxDef_12234) : aux_sym_1422.G.auxDef_12186 := by
  rintro σ N x y ⟨τ, τ', hτ', rfl, rfl⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have h_step_16341 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, h_step_17229, aux_sym_2961, hlj⟩ := aux_lem_12229 (aux_sym_8934 τ)
  obtain ⟨L, -, hc⟩ := aux_sym_8266.aux_sym_6392.aux_lem_24018 l h_step_17229 aux_sym_2961
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : aux_sym_1422.P.aux_sym_3518 (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ hτ) = aux_sym_8934 τ := by
    rw [eq_of_complex_lem_715, div_one, aux_sym_1422.complex_eq_lem_22]
  have h_step_316 : aux_sym_1422.P.aux_sym_3518 L = aux_sym_8934 τ := (aux_sym_1422.J.aux_lem_24236.2.1 L l hc).trans hlj
  obtain ⟨s, hs, h_step_3799⟩ := aux_sym_1422.J.aux_lem_24236.2.2 _ L (hj0.trans h_step_316.symm)
  have aux_sym_6271 : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ hτ).lattice : Set ℂ) := by
      rw [h_step_3799]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s h_step_16341
  have h_step_12667 : (N : ℂ) * (s / N) ∈ L.lattice := (aux_sym_6271 _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have aux_sym_2099 : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk h_step_20801
    obtain ⟨m, n, e⟩ := (aux_sym_6271 _).1 h_step_20801
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have aux_sym_7858 : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := aux_sym_1422.J.AuxNs2599.eq_zero_of_complex_lem_110 τ aux_sym_7858
    have hk' : (k : ℤ) = N * m := by linarith
    have h_step_55697 : (0 : ℤ) < N := by exact_mod_cast hN
    have h_step_49685 : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := aux_sym_8266.aux_sym_6392.AuxNs4934.complex_iff_lem_79 L (s / N) N hN h_step_12667
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have h_step_52295 : (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (aux_sym_6271 _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (aux_sym_6271 _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have h_step_16498 : aux_sym_1422.P.aux_sym_3518 L' = aux_sym_8934 τ' := by
    rw [← aux_eq_lem_8270 _ _ h_step_52295, eq_of_complex_lem_715, hq, aux_sym_1422.complex_eq_lem_22]
  have h_step_41279 : σ l ≠ 0 := (map_ne_zero σ).mpr h_step_17229
  have hσ1 : σ l ≠ 1 := fun h => aux_sym_2961 (σ.injective (h.trans σ.map_one.symm))
  obtain ⟨aux_sym_899, h_step_15179, hcs⟩ := aux_sym_8266.aux_sym_6392.aux_lem_24018 (σ l) h_step_41279 hσ1
  obtain ⟨-, -, hsurj⟩ := aux_sym_8266.aux_sym_6392.AuxNs5462.complex_iff_lem_27 (σ l) aux_sym_899 hcs
  obtain ⟨w'', hw''⟩ := hsurj (aux_decl_699 σ l (complexDef_307 L l (s / N)))
  have key : ∀ k : ℕ, (k : ℂ) * w'' ∈ aux_sym_899.lattice ↔ (k : ℂ) * (s / N) ∈ L.lattice := by
    intro k
    rw [aux_lem_13086 (σ l) aux_sym_899 hcs, aux_lem_13086 l L hc]
    change k • aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 aux_sym_899 (aux_sym_8266.aux_decl_67 (σ l)) (aux_sym_8266.aux_sym_7379 (σ l)) w'' = 0 ↔ _
    rw [hw'', ← map_nsmul, map_eq_zero_iff _ (injective_of_ring_hom_complex_lem σ l)]
  obtain ⟨L'', h_step_21556⟩ := aux_sym_8266.aux_sym_6392.AuxNs4934.complex_iff_lem_79 aux_sym_899 w'' N hN ((key N).2 h_step_12667)
  obtain ⟨h2, h3⟩ := hTR σ l L aux_sym_899 hc hcs (s / N) N hN h_step_12667 L' hL' w'' hw'' L'' h_step_21556
  have hR := of_complex_lem_478 (σ l) aux_sym_899 L'' hcs h_step_15179 w'' h_step_21556 N hN ((key N).2 h_step_12667)
    (fun k hk h_step_20801 => aux_sym_2099 k hk ((key k).1 h_step_20801))
  rwa [eq_of_ring_hom_complex_lem_92 σ L' L'' h2 h3, h_step_16498, aux_sym_1422.J.aux_lem_24236.2.1 aux_sym_899 (σ l) hcs, eq_of_ring_hom_complex_lem_19, hlj] at hR

end

end aux_sym_1422.G.AuxNs818

namespace aux_sym_1422.G

theorem aux_lem_17992 : auxDef_12186 := AuxNs818.aux_lem_10280 aux_lem_6662

end aux_sym_1422.G
