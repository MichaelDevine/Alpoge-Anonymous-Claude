import Proofs.WittVector.WittNumberFieldMvpoly43
import Proofs.WittVector.WittNumberFieldDerivation
import Proofs.NumberField.NumberFieldMvpolyPolyLe12
import Proofs.Polynomial.PolyMatrixFinrankEq2
import Proofs.Polynomial.PolyMatrixRingHom2

noncomputable section
namespace aux_sym_5167.AuxNs4750.AuxNs3337
open NumberField Polynomial aux_sym_4249
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open aux_sym_5167.aux_sym_349 (aux_sym_2211)

section Ring
variable {R : Type} [CommRing R]

def polyDef_81 (l : ℕ) (G : R[X][X]) : R[X][X] := (l : R[X][X]) * derivative G - D.aux_decl_807 G

theorem eq_of_poly_ring_hom_lem_57 {S : Type} [CommRing S] (f : R →+* S) {G : R[X][X]} (hG : G.Monic) (H : R[X][X]) :
    (aux_sym_2804 G H).map f = aux_sym_2804 (G.map (mapRingHom f)) (H.map (mapRingHom f)) := by
  have h := D.norm_of_poly_ring_hom_lem_2 (mapRingHom f) hG H
  rw [coe_mapRingHom] at h
  exact h

theorem of_ring_hom_lem_163 {S : Type} [CommRing S] [Nontrivial S] (f : R →+* S) {a N : ℕ} {G : R[X][X]}
    (hG : AuxNs38 a N G) : AuxNs38 a N (G.map (mapRingHom f)) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i => by
    rw [coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (hG.wt i)⟩

theorem eq_of_poly_ring_hom_lem_41 {S T : Type} [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) (G : R[X][X]) :
    (G.map (mapRingHom f)).map (mapRingHom g) = G.map (mapRingHom (g.comp f)) := by
  rw [Polynomial.map_map, mapRingHom_comp]

theorem poly_of_ring_hom_lem_3 {S : Type} [CommRing S] (f : R →+* S) (l : ℕ) (G : R[X][X]) :
    (polyDef_81 l G).map (mapRingHom f) =
      (l : S[X][X]) * derivative (G.map (mapRingHom f)) - D.aux_decl_807 (G.map (mapRingHom f)) := by
  rw [polyDef_81, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast, derivative_map, D.eq_of_poly_ring_hom_lem_24]

theorem poly_coeff_le_lem_71 {a N : ℕ} {G : R[X][X]} (hG : AuxNs38 a N G) (i : ℕ) :
    ((derivative G).coeff i).natDegree ≤ a * (N - i) := by
  rw [coeff_derivative]
  have hc : ((i : R[X]) + 1) = C ((i : R) + 1) := by simp
  rw [hc]
  exact (natDegree_mul_C_le _ _).trans ((hG.wt (i + 1)).trans (Nat.mul_le_mul_left a (by omega)))

theorem poly_coeff_le_lem_44 {a N : ℕ} {G : R[X][X]} (hG : AuxNs38 a N G) (i : ℕ) :
    ((D.aux_decl_807 G).coeff i).natDegree ≤ a * (N - i) := by
  rw [D.coeff_eq_of_poly_lem_38]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hG.wt i))

theorem poly_coeff_le_lem_47 {a N : ℕ} {G : R[X][X]} (hG : AuxNs38 a N G) (l i : ℕ) :
    ((polyDef_81 l G).coeff i).natDegree ≤ a * (N - i) := by
  rw [polyDef_81, coeff_sub, ← map_natCast (C : R[X] →+* R[X][X]) l, coeff_C_mul]
  refine (natDegree_sub_le _ _).trans (max_le ?_ (poly_coeff_le_lem_44 hG i))
  rw [← map_natCast (C : R →+* R[X]) l]
  exact (natDegree_C_mul_le _ _).trans (poly_coeff_le_lem_71 hG i)

theorem poly_le_lem_78 {a N : ℕ} {G : R[X][X]} (hG : AuxNs38 a N G) (l : ℕ) :
    (polyDef_81 l G).natDegree ≤ N := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [← map_natCast (C : R[X] →+* R[X][X]) l]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
  · exact (D.AuxNs5388.aux_decl_807 (A := N) (T := a * N) ⟨hG.deg.le, fun i => (hG.wt i).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩).1

theorem finset_coeff_mem_of_poly_lem_5 {K : Type} [Field K] (ψ : R →+* K) (P : R[X]) {n : ℕ} (hP : P.natDegree ≤ n) (m : ℕ)
    (x w : R) (hw : ψ w ≠ 0) :
    ψ (∑ j ∈ Finset.range (n + 1), P.coeff j * x ^ j * w ^ (m * (n - j))) =
      ψ w ^ (m * n) * (P.map ψ).eval (ψ x / ψ w ^ m) := by
  rw [eval_eq_sum_range' (n := n + 1) (lt_of_le_of_lt (natDegree_map_le.trans hP) (Nat.lt_succ_self n)),
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [coeff_map, map_mul, map_mul, map_pow, map_pow, div_pow, ← pow_mul]
  have hsplit : ψ w ^ (m * n) = ψ w ^ (m * (n - j)) * ψ w ^ (m * j) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj']
  rw [hsplit]
  have h_step_31256 : ψ w ^ (m * j) ≠ 0 := pow_ne_zero _ hw
  field_simp

theorem mvpoly_eval_eq_of_ring_hom_lem_17 {S σ : Type} [CommRing S] (φ : R →+* S) (g : σ → R) (P : MvPolynomial σ R) :
    φ (MvPolynomial.eval g P) = MvPolynomial.eval (φ ∘ g) (MvPolynomial.map φ P) := by
  rw [MvPolynomial.eval_map]
  show φ (MvPolynomial.eval₂ (RingHom.id R) g P) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

end Ring

section AuxNs6858
variable {F : Type} [Field F] [NumberField F]

theorem exp_le_lem_41 {v : 𝓞 F} {b : ℝ} (h : aux_sym_2211 v ≤ b) : house (v : F) ≤ Real.exp b := by
  calc house (v : F) ≤ max 1 (house (v : F)) := le_max_right _ _
    _ = Real.exp (aux_sym_2211 v) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

theorem aux_le_lem_2355 {v : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (h : house (v : F) ≤ Real.exp b) : aux_sym_2211 v ≤ b := by
  unfold aux_sym_349.aux_sym_2211
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hb) h

theorem aux_le_lem_1580 (x y : 𝓞 F) : aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := D.log_le_lem_130 x y

theorem aux_lem_30658 : aux_sym_2211 (1 : 𝓞 F) = 0 := by
  unfold aux_sym_349.aux_sym_2211
  have h : ((1 : 𝓞 F) : F) = ((1 : ℤ) : F) := by simp
  rw [h, house_intCast]
  simp

theorem aux_le_lem_2234 (x : 𝓞 F) (k : ℕ) : aux_sym_2211 (x ^ k) ≤ k * aux_sym_2211 x := by
  induction k with
  | zero => rw [pow_zero, aux_lem_30658]; simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    linarith [aux_le_lem_1580 (x ^ k) x]

theorem exp_lem {G : (𝓞 F)[X][X]} {Λ : ℝ} (h : aux_sym_5701 G Λ) : D.AuxNs2288 G (Real.exp Λ) :=
  fun e => exp_le_lem_41 (h e.1 e.2)

theorem of_exp_lem_26 {G : (𝓞 F)[X][X]} {Λ : ℝ} (hΛ : 0 ≤ Λ) (h : D.AuxNs2288 G (Real.exp Λ)) : aux_sym_5701 G Λ :=
  fun i j => aux_le_lem_2355 hΛ (h (i, j))

theorem aux_lem_27725 {P : (𝓞 F)[X][X]} {B : ℝ} (n : ℕ) (hP : D.AuxNs2288 P B) :
    D.AuxNs2288 ((n : (𝓞 F)[X][X]) * P) (n * B) := by
  rintro ⟨i, j⟩
  have hc : D.auxDef_1910 ((n : (𝓞 F)[X][X]) * P) (i, j) = (n : 𝓞 F) * D.auxDef_1910 P (i, j) := by
    unfold D.auxDef_1910
    rw [← map_natCast (C : (𝓞 F)[X] →+* (𝓞 F)[X][X]) n, coeff_C_mul, ← map_natCast (C : 𝓞 F →+* (𝓞 F)[X]) n,
      coeff_C_mul]
  rw [hc]
  have h1 : (((n : 𝓞 F) * D.auxDef_1910 P (i, j) : 𝓞 F) : F) = ((n : ℤ) : F) * ((D.auxDef_1910 P (i, j) : 𝓞 F) : F) := by
    push_cast; rfl
  rw [h1]
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, show ((|(n : ℤ)| : ℤ) : ℝ) = (n : ℝ) by simp]
  exact mul_le_mul_of_nonneg_left (hP (i, j)) (Nat.cast_nonneg n)

theorem of_log_lem_24 {a N l : ℕ} {G : (𝓞 F)[X][X]} {Λ : ℝ} (hG : AuxNs38 a N G) (hB : aux_sym_5701 G Λ)
    (hl : Real.log (l + 1) ≤ Λ) (ha : 1 ≤ a) (hN : 2 ≤ N) :
    aux_sym_5701 (polyDef_81 l G) (2 * Λ + aux_sym_363 a N 1) ∧ aux_sym_5701 (derivative G) (2 * Λ + aux_sym_363 a N 1) ∧
      aux_sym_5701 G (2 * Λ + aux_sym_363 a N 1) := by
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)).trans hl
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : aux_sym_363 a N 1 = 30 * a * N ^ 2 := by simp [aux_sym_363]
  have h_step_16038 : (N : ℝ) ≤ aux_sym_363 a N 1 := by rw [hb]; nlinarith
  have h_step_55291 : ((a * N : ℕ) : ℝ) ≤ aux_sym_363 a N 1 := by push_cast; rw [hb]; nlinarith
  have aux_sym_989 : 0 ≤ aux_sym_363 a N 1 := by rw [hb]; positivity
  have hbe : aux_sym_363 a N 1 ≤ Real.exp (aux_sym_363 a N 1) := by linarith [Real.add_one_le_exp (aux_sym_363 a N 1)]
  have aux_sym_4735 : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have h_step_3645 : (l : ℝ) + 1 ≤ Real.exp Λ := by
    have := Real.exp_le_exp.2 hl
    rwa [Real.exp_log (by positivity)] at this
  have aux_sym_4200 : Real.exp (2 * Λ + aux_sym_363 a N 1) = Real.exp Λ * Real.exp Λ * Real.exp (aux_sym_363 a N 1) := by
    rw [two_mul, Real.exp_add, Real.exp_add]
  have h_step_46660 : 0 ≤ 2 * Λ + aux_sym_363 a N 1 := by linarith
  have hC := exp_lem hB
  have aux_sym_903 : D.AuxNs5388 N (a * N) G :=
    ⟨hG.deg.le, fun i => (hG.wt i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩
  have h_step_10585 := D.AuxNs2288.aux_lem_224 aux_sym_903 hC
  have h_step_53920 := D.AuxNs2288.aux_decl_807 aux_sym_903 hC
  have hH := (aux_lem_27725 l h_step_10585).aux_sym_60 h_step_53920
  have h_step_8288 : 1 ≤ Real.exp (aux_sym_363 a N 1) := Real.one_le_exp aux_sym_989
  have h_step_4308 : 0 ≤ Real.exp Λ := (Real.exp_pos Λ).le
  refine ⟨of_exp_lem_26 h_step_46660 (hH.mono ?_), of_exp_lem_26 h_step_46660 (h_step_10585.mono ?_), of_exp_lem_26 h_step_46660 (hC.mono ?_)⟩
  · rw [aux_sym_4200]
    have h1 : (l : ℝ) * (N * Real.exp Λ) + ((a * N : ℕ) : ℝ) * Real.exp Λ ≤ ((l : ℝ) + 1) * aux_sym_363 a N 1 * Real.exp Λ := by
      have h_step_17229 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith [mul_le_mul_of_nonneg_left h_step_16038 h_step_17229]
    have h2 : ((l : ℝ) + 1) * aux_sym_363 a N 1 * Real.exp Λ ≤ Real.exp Λ * Real.exp (aux_sym_363 a N 1) * Real.exp Λ := by
      gcongr
    linarith
  · rw [aux_sym_4200]
    have : (N : ℝ) ≤ Real.exp Λ * Real.exp (aux_sym_363 a N 1) := by nlinarith
    nlinarith
  · rw [aux_sym_4200]
    nlinarith

end AuxNs6858

section Reduction
variable {F : Type} [Field F] [NumberField F]

theorem ne_zero_of_witt_ring_hom_lem {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)) (u : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) : D.aux_decl_983 (σ u) ≠ 0 := by
  intro h0
  apply hp
  obtain ⟨v, aux_sym_6589⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {u}))
  have h1 : (((Ideal.absNorm (Ideal.span {u}) : ℕ)) : aux_sym_7932 p) = 0 := by
    have := congrArg (D.aux_decl_983.comp σ) aux_sym_6589
    rw [map_mul, map_natCast] at this
    rw [← this]
    simp [h0]
  rw [Ideal.absNorm_span_singleton, CharP.cast_eq_zero_iff (aux_sym_7932 p) p] at h1
  exact Int.natCast_dvd.2 h1

end Reduction

theorem aux_lem_19674 {c e Λ L aux_sym_867 : ℝ} (hc : 4 ≤ c) (he : 1 ≤ e) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L)
    (h_step_32148 : aux_sym_867 = (30 * c) ^ 4 * (1 + (2 * Λ + 30 * c))) :
    50 * e * (c + 1) ^ 2 * (1 + aux_sym_867) + (30 * c * e) ^ 10 * (1 + Λ) + e * L + e * L + e * Λ +
      e * (aux_sym_867 + c * L + (c + 1)) ≤ (30 * c * e) ^ 12 * (1 + Λ) + 30 * c * e * L := by
  have hb1 : 30 * c ≤ 30 * c * e := by nlinarith
  have h_step_42796 : e ≤ 30 * c * e := by nlinarith
  have hc1 : c + 1 ≤ 30 * c * e := by nlinarith
  have h_step_7490 : 120 ≤ 30 * c * e := by nlinarith
  have h_step_37839 : 0 ≤ aux_sym_867 := by rw [h_step_32148]; exact mul_nonneg (by positivity) (by linarith)
  have h_step_53533 : e * L + e * L + e * (c * L) ≤ 30 * c * e * L := by
    have : 0 ≤ e * L := mul_nonneg (by linarith) hL
    nlinarith
  set b := 30 * c * e with hb
  set T := 1 + Λ with hT
  have aux_sym_9572 : 1 ≤ T := by linarith
  have aux_sym_989 : 0 < b := by linarith
  have h4 : (30 * c) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by linarith) hb1 4
  have aux_sym_7472 : 1 + (2 * Λ + 30 * c) ≤ 3 * b * T := by nlinarith
  have h_step_23962 : aux_sym_867 ≤ 3 * b ^ 5 * T := by
    rw [h_step_32148]
    calc (30 * c) ^ 4 * (1 + (2 * Λ + 30 * c)) ≤ b ^ 4 * (3 * b * T) :=
          mul_le_mul h4 aux_sym_7472 (by linarith) (by positivity)
      _ = 3 * b ^ 5 * T := by ring
  have h_step_53896 : 1 ≤ b ^ 5 := one_le_pow₀ (by linarith)
  have h_step_7211 : b ≤ b ^ 5 * T := by
    have : b ≤ b ^ 5 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) (show 1 ≤ 5 by norm_num)
    nlinarith
  have h_step_24568 : 0 < b ^ 8 := pow_pos aux_sym_989 8
  have h_step_15161 : 0 < b ^ 6 := pow_pos aux_sym_989 6
  have aux_sym_9482 : b ^ 8 * 200 ≤ b ^ 10 := by
    have : b ^ 10 = b ^ 8 * b ^ 2 := by ring
    rw [this]
    have hb2 : 200 ≤ b ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hb2 h_step_24568.le
  have aux_sym_8279 : b ^ 6 * 4 ≤ b ^ 10 := by
    have : b ^ 10 = b ^ 6 * b ^ 4 := by ring
    rw [this]
    have h2 : (2 : ℝ) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ b by linarith) 4
    have : (4 : ℝ) ≤ b ^ 4 := by norm_num at h2; linarith
    exact mul_le_mul_of_nonneg_left this h_step_15161.le
  have p1 : b ≤ b ^ 10 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) (show 1 ≤ 10 by norm_num)
  have t1 : 50 * e * (c + 1) ^ 2 * (1 + aux_sym_867) ≤ b ^ 10 * T := by
    have h1 : 1 + aux_sym_867 ≤ 4 * b ^ 5 * T := by nlinarith
    have h2 : e * (c + 1) ^ 2 ≤ b ^ 3 := by
      have : (c + 1) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) hc1 2
      calc e * (c + 1) ^ 2 ≤ b * b ^ 2 := mul_le_mul h_step_42796 this (by positivity) aux_sym_989.le
        _ = b ^ 3 := by ring
    calc 50 * e * (c + 1) ^ 2 * (1 + aux_sym_867) = 50 * (e * (c + 1) ^ 2) * (1 + aux_sym_867) := by ring
      _ ≤ 50 * b ^ 3 * (4 * b ^ 5 * T) := by
          apply mul_le_mul (by linarith) h1 (by linarith) (by positivity)
      _ = (b ^ 8 * 200) * T := by ring
      _ ≤ b ^ 10 * T := mul_le_mul_of_nonneg_right aux_sym_9482 (by linarith)
  have aux_sym_9222 : e * Λ ≤ b ^ 10 * T := by nlinarith
  have aux_sym_8421 : e * (aux_sym_867 + (c + 1)) ≤ b ^ 10 * T := by
    have h1 : aux_sym_867 + (c + 1) ≤ 4 * b ^ 5 * T := by nlinarith
    calc e * (aux_sym_867 + (c + 1)) ≤ b * (4 * b ^ 5 * T) := mul_le_mul h_step_42796 h1 (by linarith) aux_sym_989.le
      _ = (b ^ 6 * 4) * T := by ring
      _ ≤ b ^ 10 * T := mul_le_mul_of_nonneg_right aux_sym_8279 (by linarith)
  have fin : 4 * (b ^ 10 * T) ≤ b ^ 12 * T := by
    have : b ^ 12 = b ^ 10 * b ^ 2 := by ring
    rw [this]
    have h0 : 0 ≤ b ^ 10 * T := by positivity
    have hb2 : 4 ≤ b ^ 2 := by nlinarith
    calc 4 * (b ^ 10 * T) ≤ b ^ 2 * (b ^ 10 * T) := mul_le_mul_of_nonneg_right hb2 h0
      _ = b ^ 10 * b ^ 2 * T := by ring
  have split : e * (aux_sym_867 + c * L + (c + 1)) = e * (aux_sym_867 + (c + 1)) + e * (c * L) := by ring
  rw [split]
  linarith

end aux_sym_5167.AuxNs4750.AuxNs3337
