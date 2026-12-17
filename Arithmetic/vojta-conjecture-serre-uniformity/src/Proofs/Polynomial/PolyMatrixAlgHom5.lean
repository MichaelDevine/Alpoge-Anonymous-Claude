import Proofs.Polynomial.PolyPrimeLt

noncomputable section
namespace aux_sym_5167.AuxNs4750
open aux_sym_5167.D hiding AuxNs838 aux_sym_10453 aux_sym_5336 aux_sym_6867 polyPrimeDef_8 polyPrimeDef_11 AuxNs506 polyPrimeDef polyPrimeEvalDef_2 polyPrimeDef_2
open Polynomial

section
variable {K : Type} [Field K]

private theorem of_poly_lem_30 {a : ℕ} {n m : ℤ} {u : K[X][X]} (h : n = m) (hu : aux_sym_7418 a n u) : aux_sym_7418 a m u := h ▸ hu

private theorem of_poly_lem_7 {G : K[X][X]} (u : K[X][X]) : G ∣ u %ₘ G - u := by
  have e := modByMonic_add_div u G
  exact ⟨-(u /ₘ G), by linear_combination e⟩

private theorem eq_of_poly_lem_229 {G : K[X][X]} {t0 s0 : K} (h0 : aux_sym_7609 G t0 s0 = 0) (u : K[X][X]) :
    aux_sym_7609 (u %ₘ G) t0 s0 = aux_sym_7609 u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [aux_sym_7609, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem of_poly_lem_262 {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} {q qs aux_sym_626 R R' : K[X][X]}
    (h : aux_sym_96 p G b c Δ q qs aux_sym_626 R R') : aux_sym_96 p G b c Δ q qs aux_sym_626 (R %ₘ G) (R' %ₘ G) := by
  unfold D.aux_sym_96 at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have e := dvd_sub h1 (of_poly_lem_7 R)
    rwa [sub_sub, add_sub_cancel] at e
  · have e := dvd_sub h2 (of_poly_lem_7 R')
    rwa [sub_sub, add_sub_cancel] at e

private theorem poly_coeff_eq_lem_26 (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have hc : ∀ f : K[X] → K[X], f 0 = 0 → ∀ i,
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    intro f hf i
    rw [finset_sum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · have hz : u.coeff i = 0 := by simpa using hi
      rw [hz, hf]
  have aux_sym_2075 : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j / h)).coeff i = u.coeff i / h :=
    hc (fun x => x / h) (by simp)
  have aux_sym_3024 : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j % h)).coeff i = u.coeff i % h :=
    hc (fun x => x % h) (by simp)
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, aux_sym_3024⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, aux_sym_2075, aux_sym_3024]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem poly_of_coeff_lem_2 {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]} (hu : u.natDegree < N)
    (hρ : ∀ i, ρ.coeff i = u.coeff i % h) : aux_sym_7418 a (((h.natDegree + a * (N - 1) : ℕ) : ℤ) - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := by
    intro h0
    apply hi
    rw [hρ, h0, EuclideanDomain.zero_mod]
  have aux_sym_11024 : i ≤ N - 1 := by
    have := le_natDegree_of_ne_zero hui
    omega
  have aux_sym_8921 : (ρ.coeff i).natDegree < h.natDegree := by
    apply natDegree_lt_natDegree hi
    rw [hρ]
    exact degree_mod_lt _ hh
  have hai : a * i ≤ a * (N - 1) := Nat.mul_le_mul_left a aux_sym_11024
  have key : (((ρ.coeff i).natDegree + a * i + 1 : ℕ) : ℤ) ≤ ((h.natDegree + a * (N - 1) : ℕ) : ℤ) := by
    exact_mod_cast (by omega : (ρ.coeff i).natDegree + a * i + 1 ≤ h.natDegree + a * (N - 1))
  push_cast at key ⊢
  linarith

private theorem alg_hom_norm_eq_lem_2 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R S) (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  have hχ : aeval x (Algebra.leftMulMatrix b x).charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card ι * aeval x (Algebra.leftMulMatrix b x).charpoly.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add (Algebra.leftMulMatrix b x).charpoly)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card ι) * e

private theorem poly_ne_zero_lem_35 {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G) (hH : ¬ G ∣ H) :
    ∃ h : K[X], h ≠ 0 ∧ ∃ aux_sym_4240 : K[X][X], G ∣ C h - H * aux_sym_4240 := by
  haveI : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  haveI : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  haveI : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rw [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
    exact hH
  · obtain ⟨y, hy⟩ := alg_hom_norm_eq_lem_2 pb.basis (AdjoinRoot.mk G H)
    obtain ⟨aux_sym_4240, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨aux_sym_4240, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem of_poly_lem_236 (h0 : auxDef_5949) {a N : ℕ} {G u : K[X][X]} {n : ℤ} (hG : aux_sym_7418 a (a * N) G) (hu : aux_sym_7418 a n u) :
    aux_sym_7418 a (n + a * N - a - 1) (aux_decl_271 G u) := by
  obtain ⟨hmul, aux_sym_1264, -, hdt, aux_sym_2511, -⟩ := h0 K a
  have e1 := hmul _ _ _ _ (aux_sym_2511 _ _ hG) (hdt _ _ hu)
  have e2 := hmul _ _ _ _ (hdt _ _ hG) (aux_sym_2511 _ _ hu)
  exact (aux_sym_1264 _ _ _ (of_poly_lem_30 (by ring) e1) (of_poly_lem_30 (by ring) e2)).2

private theorem poly_lem_128 (h0 : auxDef_5949) {a N : ℕ} {G X Y : K[X][X]} {h : K[X]} {n : ℤ} (hG : G.Monic)
    (hN : G.natDegree = N) (hwG : aux_sym_7418 a (a * N) G) (hh : h ≠ 0) (hd : G ∣ C h * Y - X) (hX : aux_sym_7418 a n X) :
    aux_sym_7418 a (n - h.natDegree) (Y %ₘ G) := by
  obtain ⟨-, -, -, -, -, aux_sym_3024, hC, -⟩ := h0 K a
  have e : C h * (Y %ₘ G) = X %ₘ G := by
    have e1 : C h * (Y %ₘ G) = (C h * Y) %ₘ G := by
      simpa only [smul_eq_C_mul] using (smul_modByMonic h Y).symm
    rw [e1]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (aux_sym_3024 N n G X hG hN hwG hX).1
  rw [← e] at hw
  exact (hC _ h _ hh).mp (of_poly_lem_30 (by ring) hw)

end

theorem aux_lem_32026 (h0 : auxDef_5949) (h2 : polyPrimeDef) (h3 : polyPrimeDef_8) (h4 : polyPrimeDef_11) : polyPrimeEvalDef_2 := by
  intro K _ _ p _ _ a N G b c Δ hA hp t0 s0 t1 h_step_41509 hΔ
  obtain ⟨hmul, aux_sym_1264, hmono, -, aux_sym_2511, -, -, h_step_16576⟩ := h0 K a
  obtain ⟨q, qs, aux_sym_626, R, R', hrep, ⟨h_step_25227, h_step_13876⟩, hR'⟩ := h2 K p a N G b c Δ hA hp
  obtain ⟨aux_sym_6653, aux_sym_8385, hsum, aux_sym_3753⟩ := h3 K p a N G b c Δ hA
  have hH := h4 K p a N G b c Δ hA hp R R' hR'
  have aux_sym_4153 : (1 : ℤ) ≤ a := by exact_mod_cast hA.a1
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.N2
  have haN : (1 : ℤ) ≤ (a : ℤ) * N - a := by nlinarith
  have hp0 : (1 : ℤ) ≤ p := by
    have := (Fact.out : p.Prime).one_lt
    omega
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by omega
  have h_step_2164 : (p : ℤ) ≤ aux_sym_165 p N := by exact_mod_cast Nat.le_add_right p _
  have hk : ((aux_sym_5336 p N + 2 * a * N : ℕ) : ℤ) = (aux_sym_5336 p N : ℤ) + 2 * a * N := by push_cast; ring
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
    have := hA.N2
    omega
  have aux_sym_9138 : aux_sym_7418 a (a * N - a) (derivative G) := aux_sym_2511 _ _ hA.aux_sym_3521
  have aux_sym_8574 : aux_sym_7418 a ((p - 1 : ℕ) : ℤ) (aux_sym_5862 p : K[X][X]) := by
    have := h_step_16576 (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have h_step_31686 := (aux_sym_1264 _ _ _ (of_poly_lem_236 h0 hA.aux_sym_3521 h_step_25227)
    (hmono _ _ _ (by linarith) (hmul _ _ _ _ (hmul _ _ _ _ aux_sym_9138 aux_sym_8574) h_step_13876))).2
  have h_step_16740 := of_poly_lem_236 h0 hA.aux_sym_3521 h_step_13876
  obtain ⟨h, hh, aux_sym_4240, hHs⟩ := poly_ne_zero_lem_35 hA.monic hA.aux_sym_4779 hH
  obtain ⟨A1, h_step_29824⟩ : ∃ A1, A1 = (C (Δ ^ p) * aux_sym_4240 * R') %ₘ G := ⟨_, rfl⟩
  obtain ⟨A2, h_step_16692⟩ : ∃ A2, A2 = (-(C (Δ ^ p) * aux_sym_4240 * aux_decl_271 G R')) %ₘ G := ⟨_, rfl⟩
  obtain ⟨m1, h_step_16186, hA1, h_step_36804⟩ := poly_coeff_eq_lem_26 h A1
  obtain ⟨aux_sym_1112, aux_sym_5470, hA2, h_step_18911⟩ := poly_coeff_eq_lem_26 h A2
  have aux_sym_4939 : G ≠ 1 := by
    intro e
    have h1 := hA.deg
    rw [e, natDegree_one] at h1
    have := hA.N2
    omega
  have h_step_17268 : A1.natDegree < N := by
    rw [h_step_29824, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic aux_sym_4939
  have h_step_2874 : A2.natDegree < N := by
    rw [h_step_16692, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic aux_sym_4939
  have h_step_27249 := poly_of_coeff_lem_2 (a := a) hh h_step_17268 h_step_36804
  have h_step_38567 := poly_of_coeff_lem_2 (a := a) hh h_step_2874 h_step_18911
  have hcast : ((h.natDegree + a * (N - 1) : ℕ) : ℤ) = h.natDegree + a * N - a := by
    rw [Nat.cast_add, Nat.cast_mul, hN1]
    ring
  have d1 : G ∣ A1 - C (Δ ^ p) * aux_sym_4240 * R' := by
    rw [h_step_29824]
    exact of_poly_lem_7 _
  have d2 : G ∣ A2 + C (Δ ^ p) * aux_sym_4240 * aux_decl_271 G R' := by
    rw [h_step_16692, ← sub_neg_eq_add]
    exact of_poly_lem_7 _
  have h_step_21930 := aux_sym_6653 q qs aux_sym_626 R R' hrep
  have aux_sym_6612 := of_poly_lem_262 (hsum _ _ _ _ _ _ _ _ _ _ (hsum _ _ _ _ _ _ _ _ _ _ aux_sym_3753 (aux_sym_8385 (-m1) _ _ _ _ _ h_step_21930))
    (aux_sym_8385 (-aux_sym_1112) _ _ _ _ _ hrep))
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * (aux_decl_271 G R - derivative G * aux_sym_5862 p * R') + -aux_sym_1112 * R) -
      (h_step_16186 * (aux_decl_271 G R - derivative G * aux_sym_5862 p * R') + aux_sym_5470 * R) := by
    have e : C h * (C (Δ ^ p) + -m1 * (aux_decl_271 G R - derivative G * aux_sym_5862 p * R') + -aux_sym_1112 * R) -
        (h_step_16186 * (aux_decl_271 G R - derivative G * aux_sym_5862 p * R') + aux_sym_5470 * R) =
        C (Δ ^ p) * (C h - (R' * aux_decl_271 G R - R * aux_decl_271 G R' - derivative G * aux_sym_5862 p * R' ^ 2) * aux_sym_4240) -
          (aux_decl_271 G R - derivative G * aux_sym_5862 p * R') * (A1 - C (Δ ^ p) * aux_sym_4240 * R') -
          R * (A2 + C (Δ ^ p) * aux_sym_4240 * aux_decl_271 G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs _) (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have aux_sym_4726 : G ∣ C h * (0 + -m1 * aux_decl_271 G R' + -aux_sym_1112 * R') - (h_step_16186 * aux_decl_271 G R' + aux_sym_5470 * R') := by
    have e : C h * (0 + -m1 * aux_decl_271 G R' + -aux_sym_1112 * R') - (h_step_16186 * aux_decl_271 G R' + aux_sym_5470 * R') =
        -(aux_decl_271 G R' * (A1 - C (Δ ^ p) * aux_sym_4240 * R')) - R' * (A2 + C (Δ ^ p) * aux_sym_4240 * aux_decl_271 G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have h_step_53111 := (aux_sym_1264 _ _ _ (hmul _ _ _ _ h_step_27249 h_step_31686) (hmono _ _ _ (by linarith) (hmul _ _ _ _ h_step_38567 h_step_25227))).1
  have h_step_30618 := (aux_sym_1264 _ _ _ (hmul _ _ _ _ h_step_27249 h_step_16740) (hmono _ _ _ (by linarith) (hmul _ _ _ _ h_step_38567 h_step_13876))).1
  have h_step_17079 := poly_lem_128 h0 hA.monic hA.deg hA.aux_sym_3521 hh dX h_step_53111
  have h_step_46694 := poly_lem_128 h0 hA.monic hA.deg hA.aux_sym_3521 hh aux_sym_4726 h_step_30618
  by_cases aux_sym_6589 : aux_sym_7609 R t0 s0 + aux_sym_7609 R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, aux_sym_626, R, R', hrep, And.intro (hmono _ _ _ (by linarith) h_step_25227) (hmono _ _ _ (by linarith) h_step_13876), aux_sym_6589⟩
  by_cases h_step_37899 : aux_sym_7609 (aux_decl_271 G R - derivative G * aux_sym_5862 p * R') t0 s0 + aux_sym_7609 (aux_decl_271 G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, h_step_21930, And.intro (hmono _ _ _ (by linarith) h_step_31686) (hmono _ _ _ (by linarith) h_step_16740), h_step_37899⟩
  refine ⟨_, _, _, _, _, aux_sym_6612, And.intro (hmono _ _ _ (by linarith) h_step_17079) (hmono _ _ _ (by linarith) h_step_46694), ?_⟩
  rw [eq_of_poly_lem_229 h_step_41509, eq_of_poly_lem_229 h_step_41509]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [aux_sym_7609, eval_add, eval_mul, eval_neg, eval_sub, eval_C, eval_pow, eval_zero] at hz aux_sym_6589 h_step_37899
  linear_combination hz + ((m1.eval (C s0)).eval t0) * h_step_37899 + ((aux_sym_1112.eval (C s0)).eval t0) * aux_sym_6589

end aux_sym_5167.AuxNs4750
