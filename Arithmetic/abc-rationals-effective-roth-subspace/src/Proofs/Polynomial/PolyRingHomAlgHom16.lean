import Proofs.Polynomial.PolyRingHomCoeff3
import Proofs.Polynomial.PolyFinrankLinIndep
import Proofs.Polynomial.PolyRingHomFinset13

noncomputable section

namespace aux_sym_4781.AuxNs6255

open Polynomial

private theorem of_poly_lem_150 {K : Type} [Field K] {a A n : ℕ} {u : K[X][X]} (hw : aux_sym_5568 a n u)
    (hA : u.natDegree ≤ A) : AuxNs2401 A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · simp [h]
  · have := hw i h
    have : (0 : ℤ) ≤ a * i := by positivity
    omega

private theorem of_poly_lem_211 {K : Type} [Field K] {A T : ℕ} {u : K[X][X]}
    (h : AuxNs2401 A T u) : AuxNs2401 (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.aux_lem_224.2⟩

theorem poly_alg_hom_eq_zero_lem :
    ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
      Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
      (∀ u w : L[X][X], u.natDegree ≤ N - 1 → polyDef_214 G u w →
        w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
      (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0) := by
  intro L _ _ N G h_step_16576 hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  set φ : L[X][X] →+* (AlgebraicClosure L)[X][X] := mapRingHom (mapRingHom ι)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective φ :=
    map_injective _ (map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := h_step_16576.map _
  have h_step_16038 : (G.map (mapRingHom ι)).natDegree = N := by rw [h_step_16576.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    ne_zero_of_poly_lem_36 hmb (by omega) (by rw [h_step_16038]; exact_mod_cast (by omega : N ≠ 0))
  have aux_sym_4448 : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [h_step_16038])
  constructor
  · intro u w hu hR
    have hRb := of_poly_ring_hom_lem_22 ι hR
    obtain ⟨aux_sym_3044, hcb⟩ := poly_exists_lem_6 (AlgebraicClosure L) _
      (u.map (mapRingHom ι)) hmb hirr ⟨w.map (mapRingHom ι), hRb⟩
    have aux_sym_6647 : u.map (mapRingHom ι) = C (C aux_sym_3044) * derivative (G.map (mapRingHom ι)) := by
      refine sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hcb ?_)
      rw [h_step_16038]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hu)
        ((natDegree_C_mul_le _ _).trans aux_sym_4448))) (by omega)
    have h_step_54951 : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, h_step_16576.coeff_natDegree,
        one_mul]
    have aux_sym_8282 := congrArg (fun q => (q.coeff (N - 1)).coeff 0) aux_sym_6647
    simp only [coeff_map, coe_mapRingHom, coeff_C_mul, derivative_map, h_step_54951, Polynomial.map_natCast,
      natCast_coeff_zero] at aux_sym_8282
    have aux_sym_6804 : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have h_step_44413 : aux_sym_3044 = ι c := by
      rw [map_div₀, aux_sym_8282, map_natCast, mul_div_cancel_right₀ aux_sym_3044 (by exact_mod_cast aux_sym_6804)]
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      simp only [φ, coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, ← h_step_44413, ← derivative_map]
      exact aux_sym_6647
    refine ⟨?_, c, hu'⟩
    have h0 : G * w = 0 := by
      rw [polyDef_214, polyDef_202, hu', eq_of_poly_lem_234] at hR
      rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left h_step_16576.ne_zero
  · intro x y hy hxy
    have h_step_20495 : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero]
        using congrArg (Polynomial.map (mapRingHom ι)) hxy
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination h_step_20495⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y = 0 := hinj <| by
        simpa [φ] using eq_zero_of_dvd_of_natDegree_lt h
          (by rw [h_step_16038]; exact natDegree_map_le.trans_lt hy)
      rw [hy0, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right h_step_16576.ne_zero, hy0⟩
    · have := natDegree_le_of_dvd h hgb
      omega

theorem poly_ne_zero_lem_34 :
    ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
      G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p →
      aux_sym_5568 a (a * N : ℕ) G →
      derivative G ≠ 0 ∧
      ((∃ u w : K[X][X], AuxNs2401 (N - 1) (a * N) u ∧ AuxNs2401 (2 * N) (2 * a * N) w ∧
        polyDef_214 G u w ∧ (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
        (∃ x y : K[X][X], AuxNs2401 (N - 1) (a * N) x ∧ AuxNs2401 (N - 1) (a * N) y ∧
          x * G + y * derivative G = 0 ∧ (x ≠ 0 ∨ y ≠ 0))) := by
  intro K _ p _ a N G G₁ G₂ hG h1 h2 aux_sym_6640 aux_sym_969 hN h_step_16365 hwt
  have aux_sym_8921 : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    have := Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff K p k).mp h) hkp
    omega
  obtain ⟨aux_sym_3055, aux_sym_2416⟩ := aux_lem_7209 K a N G G₁ G₂ hG h1 h2 hN hwt
  have aux_sym_8407 : AuxNs2401 G₁.natDegree (a * G₁.natDegree) G₁ := of_poly_lem_150 aux_sym_3055 le_rfl
  have aux_sym_6691 : AuxNs2401 G₂.natDegree (a * G₂.natDegree) G₂ := of_poly_lem_150 aux_sym_2416 le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, aux_sym_8921]
  have hg : derivative G ≠ 0 :=
    ne_zero_of_poly_lem_36 (hG ▸ h1.mul h2) (by omega)
      (by rw [hN]; exact hcast N (by omega) h_step_16365)
  refine ⟨hg, ?_⟩
  have bG : AuxNs2401 N (a * N) G := by rw [hG, ← aux_sym_8921, mul_add]; exact aux_sym_8407.mul aux_sym_6691
  have aux_sym_2759 := of_poly_lem_211 aux_sym_8407
  have aux_sym_3268 := of_poly_lem_211 aux_sym_6691
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, aux_sym_3268.aux_sym_191.mono (by omega) (by omega),
      (aux_sym_6691.aux_lem_207 _).mono (by omega) (by omega), ?_,
      Or.inl (neg_ne_zero.mpr (ne_zero_of_poly_lem_36 h2 aux_sym_969 (hcast _ aux_sym_969 (by omega))))⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    have hR := of_poly_lem_215 G₁ G₂
    rw [← hG] at hR
    refine Or.inl ⟨_, _, (aux_sym_2759.mul aux_sym_6691).mono (by omega) (by omega), ?_, hR, Or.inr hex⟩
    have aux_sym_8675 := bG.aux_lem_224
    have h_step_49953 := bG.aux_decl_487
    have aux_sym_10597 : AuxNs2401 N (a * N) (derivative G₂ * aux_decl_487 G₁ -
        aux_decl_487 G₂ * derivative G₁) :=
      ((aux_sym_6691.aux_lem_224.mul aux_sym_8407.aux_decl_487).mono (by omega) (by omega)).aux_sym_60
        ((aux_sym_6691.aux_decl_487.mul aux_sym_8407.aux_lem_224).mono (by omega) (by omega))
    have aux_sym_4334 : ∀ {A T : ℕ} {v : K[X][X]}, AuxNs2401 A T v →
        AuxNs2401 (N + A) (a * N + T) (auxDef_413 G v) := fun aux_sym_6589 =>
      (aux_sym_8675.mul aux_sym_6589.aux_decl_487).aux_sym_60 (h_step_49953.mul aux_sym_6589.aux_lem_224)
    have h_step_1723 : 2 * a * N = a * N + a * N := by ring
    have t1 := ((aux_sym_8407.aux_lem_224.mul aux_sym_6691.aux_lem_224).mul aux_sym_10597).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t2 := (aux_sym_6691.aux_lem_224.mul (aux_sym_4334 aux_sym_8407.aux_lem_224)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have aux_sym_9222 := (aux_sym_8407.aux_lem_224.mul (aux_sym_4334 aux_sym_6691.aux_lem_224)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t11 := t1.add t1
    rw [← two_mul] at t11
    exact (t11.aux_sym_191.add t2).aux_sym_60 aux_sym_9222

end aux_sym_4781.AuxNs6255
