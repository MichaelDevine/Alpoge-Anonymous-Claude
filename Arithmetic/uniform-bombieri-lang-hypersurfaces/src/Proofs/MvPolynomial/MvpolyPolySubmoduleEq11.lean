import Proofs.General.AuxLemmas303
import Proofs.MvPolynomial.MvpolyPolyRingHom44
import Proofs.MvPolynomial.MvpolyPolyFinrank17
import Proofs.MvPolynomial.MvpolyPolyFinrank6

noncomputable section

open MvPolynomial

namespace aux_sym_5167.AuxNs5459.AuxNs365

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {t : K} {Δ : MvPolynomial (Fin n) k} {Z : aux_sym_280 n}

omit [Field K] [Algebra k K] in
theorem poly_eq_of_mvpoly_lem_6 (P : Polynomial (MvPolynomial (Fin n) k)) :
    (aux_sym_4501 P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective
    (MvPolynomial.map_injective _ (algebraMap k ℂ).injective) P

theorem eq_zero_of_mvpoly_poly_lem_13 (aux_sym_5944 : AuxNs5296 ξ t Δ Z) {Q : Polynomial (MvPolynomial (Fin n) k)}
    (hQ : Q.natDegree < Z.eqn.natDegree) (h0 : auxDef_7241 ξ t Q = 0) : Q = 0 := by
  obtain ⟨-, ⟨P, hP, -, hdvd⟩, -⟩ := aux_sym_5944
  rw [hP, poly_eq_of_mvpoly_lem_6] at hQ
  exact Polynomial.eq_zero_of_dvd_of_natDegree_lt ((hdvd Q).1 h0) hQ

theorem aeval_ne_zero_lem_13 (aux_sym_5944 : AuxNs5296 ξ t Δ Z) : aeval ξ Δ ≠ 0 := by
  intro h
  have hC : Polynomial.C Δ = 0 :=
    eq_zero_of_mvpoly_poly_lem_13 aux_sym_5944 (by rw [Polynomial.natDegree_C]; exact Z.degree_pos)
      (by rw [poly_aeval_eq_of_mvpoly_lem_7]; exact h)
  apply Z.aux_sym_2307
  rw [aux_sym_5944.1, Polynomial.C_eq_zero.1 hC, map_zero]

omit [Algebra k ℂ] in
theorem aux_lem_23938 {κ : Type} {g : κ → K} {f D : K} (hD : D ≠ 0)
    (h : AuxNs4911 k (fun l => D * g l) (f * D)) : AuxNs4911 k g f := by
  intro O hO
  obtain ⟨l, hl⟩ := h O hO
  refine ⟨l, ?_⟩
  simp only [map_mul] at hl
  have aux_sym_6589 : O.valuation D ≠ 0 := by simpa using hD
  rw [mul_comm (O.valuation D)] at hl
  exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 aux_sym_6589)).1 hl

omit [Algebra k ℂ] [Field K] [Algebra k K] in
theorem complex_norm_le_lem_142 (y : AuxStruct22 n) (j : ℕ) :
    (1 + aux_sym_1914 y) ^ j ≤ ((n : ℝ) + 1) ^ j * ∑ l, (‖(Fin.cons 1 y : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j := by
  set a : Fin (n + 1) → ℝ := fun l => ‖(Fin.cons 1 y : Fin (n + 1) → ℂ) l‖ ^ 2 with ha
  have hsum : 1 + aux_sym_1914 y = ∑ l, a l := by
    simp [ha, Fin.sum_univ_succ, aux_sym_1914]
  obtain ⟨l₀, -, hl₀⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have h1 : ∑ l, a l ≤ ((n : ℝ) + 1) * a l₀ := by
    have := Finset.sum_le_card_nsmul Finset.univ a (a l₀) fun l _ => hl₀ l (Finset.mem_univ l)
    simpa [nsmul_eq_mul] using this
  have h0 : 0 ≤ ∑ l, a l := Finset.sum_nonneg fun l _ => by positivity
  have h2 : a l₀ ^ j ≤ ∑ l, a l ^ j :=
    Finset.single_le_sum (f := fun l => a l ^ j) (fun l _ => by positivity) (Finset.mem_univ l₀)
  rw [hsum]
  calc (∑ l, a l) ^ j ≤ (((n : ℝ) + 1) * a l₀) ^ j := pow_le_pow_left₀ h0 h1 j
    _ = ((n : ℝ) + 1) ^ j * a l₀ ^ j := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

def mvpolyDef_126 : Fin (n + 1) → MvPolynomial (Fin n) k := Fin.cons 1 MvPolynomial.X

omit [Algebra k ℂ] in
theorem aeval_eq_lem_16 (ξ : Fin n → K) (l : Fin (n + 1)) :
    aeval ξ (mvpolyDef_126 (k := k) l) = (Fin.cons 1 ξ : Fin (n + 1) → K) l := by
  refine Fin.cases ?_ (fun i => ?_) l <;> simp [mvpolyDef_126]

omit [Field K] [Algebra k K] in
theorem alg_hom_complex_lem_17 (y : AuxStruct22 n) (l : Fin (n + 1)) :
    eval y (map (algebraMap k ℂ) (mvpolyDef_126 (k := k) l)) =
      (Fin.cons 1 y : Fin (n + 1) → ℂ) l := by
  refine Fin.cases ?_ (fun i => ?_) l <;> simp [mvpolyDef_126]

omit [Field K] [Algebra k K] in
theorem mvpoly_poly_of_complex_lem_3 {m : ℕ} (c : Fin m → ℂ) (F : Fin m → Polynomial (MvPolynomial (Fin n) k))
    (p : AuxStruct22 n × ℂ) :
    aux_sym_636 (∑ a, Polynomial.C (MvPolynomial.C (c a)) * aux_sym_4501 (F a)) p =
      ∑ a, c a * auxDef_11006 p (F a) := by
  simp [aux_sym_636, Polynomial.eval₂_finsetSum, eq_of_mvpoly_poly_lem_27]

theorem of_mvpoly_poly_lem_51 {M : ℕ} {x : Fin (M + 1) → K} {C : Cone (M + 1) n} {u : AuxNs804 C Z}
    (h_step_35767 : mvpolyPolyLinIndepDef_3) (hL : mvpolyPolyComplexDef_17 x ξ t Δ u) {m : ℕ} (c : Fin m → ℂ)
    (hc : LinearIndependent k c)
    (F : Fin m → Polynomial (MvPolynomial (Fin n) k)) (E j : ℕ) (B : ℝ)
    (hb : ∀ p ∈ Z.aux_sym_8060,
      ‖∑ a, c a * auxDef_11006 p (F a)‖ ^ 2 * aux_sym_1914 (u.aux_sym_296 p) ^ E ≤ B * (1 + aux_sym_1914 p.1) ^ j)
    (a : Fin m) : AuxNs6166 k x ξ E j (auxDef_7241 ξ t (F a)) := by
  obtain ⟨aux_sym_5944, he, hX⟩ := hL
  choose X h_step_49806 h_step_53184 using hX
  intro b
  have h_step_6291 := h_step_35767 k K (Fin (n + 1)) (Fin m) n ξ t Δ Z c (fun a => F a * X b ^ E)
    (fun l => Polynomial.C (Δ ^ E * mvpolyDef_126 l ^ j)) (B * ((n : ℝ) + 1) ^ j) aux_sym_5944 hc ?_ a
  · refine aux_lem_23938 (pow_ne_zero E (aeval_ne_zero_lem_13 aux_sym_5944)) ?_
    have hg : (fun l => auxDef_7241 ξ t (Polynomial.C (Δ ^ E * mvpolyDef_126 l ^ j))) =
        fun l => aeval ξ Δ ^ E * (Fin.cons 1 ξ : Fin (n + 1) → K) l ^ j := by
      funext l
      rw [poly_aeval_eq_of_mvpoly_lem_7, map_mul, map_pow, map_pow, aeval_eq_lem_16]
    have hf : auxDef_7241 ξ t (F a * X b ^ E) = auxDef_7241 ξ t (F a) * x b ^ E * aeval ξ Δ ^ E := by
      rw [← eq_of_mvpoly_poly_lem_56, map_mul, map_pow, eq_of_mvpoly_poly_lem_56, eq_of_mvpoly_poly_lem_56, h_step_53184 b]
      ring
    rw [hg, hf] at h_step_6291
    exact h_step_6291
  · intro p hp
    set D := eval p.1 Z.aux_sym_8326
    have hD : D ≠ 0 := hp.2
    have h_step_55233 : auxDef_11006 p (X b) = u.aux_sym_296 p b * D := by
      rw [eq_of_mvpoly_poly_lem_27, ← h_step_49806 b]
      simp only [AuxNs804.aux_sym_296, aux_sym_280.aux_sym_177, he, pow_one, D]
      exact (div_mul_cancel₀ _ hD).symm
    have hsum : ∑ a, c a * aux_sym_636 (aux_sym_4501 (F a * X b ^ E)) p =
        (∑ a, c a * auxDef_11006 p (F a)) * (u.aux_sym_296 p b * D) ^ E := by
      simp only [← eq_of_mvpoly_poly_lem_27, map_mul, map_pow, h_step_55233, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hG : (fun l => aux_sym_636 (aux_sym_4501 (Polynomial.C (Δ ^ E * mvpolyDef_126 l ^ j))) p) =
        fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j := by
      funext l
      rw [← eq_of_mvpoly_poly_lem_27, poly_alg_hom_eq_of_mvpoly_lem_5, map_mul, map_pow, map_pow, ← aux_sym_5944.1, map_mul, map_pow,
        map_pow,
        alg_hom_complex_lem_17]
    rw [hsum, hG]
    set σ := ∑ a, c a * auxDef_11006 p (F a)
    set Y := u.aux_sym_296 p
    have hn : aux_sym_1914 (fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j) =
        (‖D‖ ^ 2) ^ E * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j := by
      simp only [aux_sym_1914, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [norm_mul, norm_pow, norm_pow]
      ring
    have hl : ‖σ * (Y b * D) ^ E‖ ^ 2 = ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E := by
      rw [norm_mul, norm_pow, norm_mul]
      ring
    rw [hn, hl]
    have h_step_5484 : ‖Y b‖ ^ 2 ≤ aux_sym_1914 Y :=
      Finset.single_le_sum (f := fun i => ‖Y i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
    have aux_sym_6233 := hb p hp
    have hpos : 0 < (1 + aux_sym_1914 p.1) ^ j := by
      have : 0 ≤ aux_sym_1914 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      positivity
    have hB : 0 ≤ B := by
      by_contra hneg
      have : B * (1 + aux_sym_1914 p.1) ^ j < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hpos
      have : 0 ≤ ‖σ‖ ^ 2 * aux_sym_1914 Y ^ E := by
        have : 0 ≤ aux_sym_1914 Y := Finset.sum_nonneg fun _ _ => by positivity
        positivity
      linarith
    have h1 : ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ B * (((n : ℝ) + 1) ^ j *
        ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) :=
      calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ ‖σ‖ ^ 2 * aux_sym_1914 Y ^ E :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h_step_5484 E) (by positivity)
        _ ≤ B * (1 + aux_sym_1914 p.1) ^ j := aux_sym_6233
        _ ≤ _ := mul_le_mul_of_nonneg_left (complex_norm_le_lem_142 p.1 j) hB
    calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E
        ≤ B * (((n : ℝ) + 1) ^ j * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) *
            (‖D‖ ^ 2) ^ E :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring

end aux_sym_5167.AuxNs5459.AuxNs365

namespace aux_sym_5167.AuxNs5459

open AuxNs365 in
theorem AuxNs3905 : AuxNs4548 := by
  intro h_step_35767 k K _ _ _ _ n M x C ξ t Δ Z u E j r S hL hS hbound
  obtain ⟨m, c, F, hc, h_step_2522, hFc⟩ := aux_lem_13 k S
  have aux_sym_5944 := hL.1
  set d := Z.eqn.natDegree
  have aux_sym_8921 : ∀ i a, F i a ∈ Polynomial.degreeLT (MvPolynomial (Fin n) k) d := by
    intro i a
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro N hN
    exact hFc i a N (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hbound i).1 hN))
  let A : Set (Polynomial (MvPolynomial (Fin n) k)) :=
    Set.range fun ia : Fin r × Fin m => F ia.1 ia.2
  have hinj : ∀ Q ∈ Submodule.span k A, auxDef_7241 ξ t Q = 0 → Q = 0 := by
    intro Q hQ h0
    have hQ' : Q ∈ (Polynomial.degreeLT (MvPolynomial (Fin n) k) d).restrictScalars k := by
      refine Submodule.span_le.2 ?_ hQ
      rintro _ ⟨⟨i, a⟩, rfl⟩
      exact aux_sym_8921 i a
    by_contra aux_sym_8036
    have hlt : Q.natDegree < d :=
      (Polynomial.natDegree_lt_iff_degree_lt aux_sym_8036).2 (Polynomial.mem_degreeLT.1 hQ')
    exact aux_sym_8036 (eq_zero_of_mvpoly_poly_lem_13 aux_sym_5944 hlt h0)
  have h_step_26873 : ∀ i, S i ∈ Submodule.span ℂ (aux_sym_4501 '' A) := by
    intro i
    rw [h_step_2522 i]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [mvpoly_poly_eq_of_complex_lem_2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F i a, ⟨(i, a), rfl⟩, rfl⟩)
  obtain ⟨s, hs, hsA⟩ := aux_sym_357 ξ t A (Set.finite_range _) hinj S hS h_step_26873
  refine ⟨s, hs, fun a => ?_⟩
  obtain ⟨_, ⟨⟨i, a'⟩, rfl⟩, hsa⟩ := hsA a
  rw [hsa]
  obtain ⟨-, B, hB⟩ := hbound i
  refine of_mvpoly_poly_lem_51 h_step_35767 hL c hc (F i) E j B (fun p hp => ?_) a'
  have := hB p hp
  rwa [h_step_2522 i, mvpoly_poly_of_complex_lem_3] at this

end aux_sym_5167.AuxNs5459
