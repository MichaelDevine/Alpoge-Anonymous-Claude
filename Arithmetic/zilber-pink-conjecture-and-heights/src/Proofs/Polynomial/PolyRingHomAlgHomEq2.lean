import Proofs.NumberField.NumberFieldMvpolyPoly47

noncomputable section
namespace aux_sym_5167.D
open Polynomial

section Deriv
variable {K : Type} [Field K]

private theorem coeff_eq_of_poly_lem_43 (u : K[X][X]) (i : ℕ) : (aux_sym_3391 u).coeff i = derivative (u.coeff i) := by
  unfold aux_sym_3391
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem eq_of_poly_lem_262 (u v : K[X][X]) : aux_sym_3391 (u + v) = aux_sym_3391 u + aux_sym_3391 v := by
  ext1 i; simp only [coeff_eq_of_poly_lem_43, coeff_add, derivative_add]

private theorem eq_of_poly_lem_210 (u v : K[X][X]) : aux_sym_3391 (u * v) = aux_sym_3391 u * v + u * aux_sym_3391 v := by
  ext1 i
  simp only [coeff_eq_of_poly_lem_43, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem poly_eq_zero_lem_14 (c : K) : aux_sym_3391 (C (C c) : K[X][X]) = 0 := by
  ext1 i; simp only [coeff_eq_of_poly_lem_43, coeff_C, coeff_zero]; split_ifs <;> simp

theorem eq_of_poly_ring_hom_lem_20 {L : Type} [Field L] (f : K →+* L) (u : K[X][X]) :
    (aux_sym_3391 u).map (mapRingHom f) = aux_sym_3391 (u.map (mapRingHom f)) := by
  ext1 i; simp only [coeff_map, coeff_eq_of_poly_lem_43, coe_mapRingHom, derivative_map]

private theorem eq_of_poly_lem_251 (G u v : K[X][X]) : aux_decl_696 G (u * v) = aux_decl_696 G u * v + u * aux_decl_696 G v := by
  simp only [aux_decl_696, eq_of_poly_lem_210, derivative_mul]; ring

theorem eq_of_poly_lem_41 (G u : K[X][X]) (c : K) : aux_decl_696 G (C (C c) * u) = C (C c) * aux_decl_696 G u := by
  rw [eq_of_poly_lem_251]; simp only [aux_decl_696, poly_eq_zero_lem_14, derivative_C, mul_zero, sub_zero, zero_mul, zero_add]

theorem eq_of_poly_ring_hom_lem_30 {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (aux_decl_696 G u).map (mapRingHom f) = aux_decl_696 (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp only [aux_decl_696, Polynomial.map_sub, Polynomial.map_mul, eq_of_poly_ring_hom_lem_20, derivative_map]

theorem of_poly_ring_hom_lem_26 {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]} (h : polyDef_18 G u w) :
    polyDef_18 (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold polyDef_18 at h ⊢
  rw [derivative_map, ← eq_of_poly_ring_hom_lem_30, ← eq_of_poly_ring_hom_lem_30, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_sub,
    ← Polynomial.map_mul, h]

theorem of_poly_lem_173 (G₁ G₂ : K[X][X]) :
    polyDef_18 (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ * (derivative G₂ * aux_sym_3391 G₁ - aux_sym_3391 G₂ * derivative G₁))) +
        derivative G₂ * aux_decl_696 (G₁ * G₂) (derivative G₁) - derivative G₁ * aux_decl_696 (G₁ * G₂) (derivative G₂)) := by
  unfold polyDef_18
  simp only [aux_decl_696, eq_of_poly_lem_210, eq_of_poly_lem_262, derivative_mul, derivative_add]
  ring

end Deriv

section Box
variable {K : Type} [Field K]

private theorem AuxNs5388.mono {A A' T T' : ℕ} {u : K[X][X]} (h : AuxNs5388 A T u) (hA : A ≤ A') (hT : T ≤ T') :
    AuxNs5388 A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

private theorem AuxNs5388.mul {A₁ A₂ T₁ T₂ : ℕ} {u v : K[X][X]} (hu : AuxNs5388 A₁ T₁ u) (aux_sym_6589 : AuxNs5388 A₂ T₂ v) :
    AuxNs5388 (A₁ + A₂) (T₁ + T₂) (u * v) :=
  ⟨natDegree_mul_le.trans (add_le_add hu.1 aux_sym_6589.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hu.2 _) (aux_sym_6589.2 _))⟩

private theorem AuxNs5388.add {A T : ℕ} {u v : K[X][X]} (hu : AuxNs5388 A T u) (aux_sym_6589 : AuxNs5388 A T v) : AuxNs5388 A T (u + v) :=
  ⟨(natDegree_add_le _ _).trans (max_le hu.1 aux_sym_6589.1), fun i => by
    rw [coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hu.2 i) (aux_sym_6589.2 i))⟩

private theorem AuxNs5388.aux_sym_191 {A T : ℕ} {u : K[X][X]} (hu : AuxNs5388 A T u) : AuxNs5388 A T (-u) :=
  ⟨by rw [natDegree_neg]; exact hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

private theorem AuxNs5388.aux_sym_60 {A T : ℕ} {u v : K[X][X]} (hu : AuxNs5388 A T u) (aux_sym_6589 : AuxNs5388 A T v) : AuxNs5388 A T (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add aux_sym_6589.aux_sym_191

theorem AuxNs5388.of_poly_lem_183 {A T : ℕ} {u : K[X][X]} (c : K) (hu : AuxNs5388 A T u) : AuxNs5388 A T (C (C c) * u) :=
  ⟨(natDegree_C_mul_le _ _).trans hu.1, fun i => by rw [coeff_C_mul]; exact (natDegree_C_mul_le _ _).trans (hu.2 i)⟩

private theorem AuxNs5388.aux_lem_224 {A T : ℕ} {u : K[X][X]} (hu : AuxNs5388 A T u) : AuxNs5388 (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right hu.1 1), fun i => by
    rw [coeff_derivative]
    refine natDegree_mul_le.trans ?_
    rw [← Nat.cast_succ, natDegree_natCast, add_zero]
    exact hu.2 _⟩

theorem AuxNs5388.aux_sym_3391 {A T : ℕ} {u : K[X][X]} (hu : AuxNs5388 A T u) : AuxNs5388 A T (aux_sym_3391 u) :=
  ⟨natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
      rw [coeff_eq_of_poly_lem_43, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hu.1 hn), derivative_zero],
    fun i => by rw [coeff_eq_of_poly_lem_43]; exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans (hu.2 i))⟩

theorem of_poly_lem_109 {a A n : ℕ} {u : K[X][X]} (hw : aux_sym_7418 a (n : ℕ) u) (hA : u.natDegree ≤ A) : AuxNs5388 A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · rw [h, natDegree_zero]; exact Nat.zero_le _
  · have := hw i h
    have : (0 : ℤ) ≤ (a : ℤ) * i := by positivity
    omega

end Box

section CharP

theorem ne_zero_of_poly_lem_36 {K : Type} [Field K] {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  have h1 := congrArg (fun q => (q.coeff (P.natDegree - 1)).coeff 0) h
  simp only [coeff_derivative, Nat.sub_add_cancel hk, hP.coeff_natDegree, one_mul, coeff_zero] at h1
  apply hc
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hk] at h1
  simpa using h1

theorem aux_lem_4950 : polyDef_179 := by
  intro hw K _ p _ a N G G₁ G₂ hG h1 h2 aux_sym_6640 aux_sym_969 hN h_step_16365 hwt
  have aux_sym_8921 : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    rw [CharP.cast_eq_zero_iff K p] at h
    have := Nat.eq_zero_of_dvd_of_lt h hkp; omega
  obtain ⟨aux_sym_3055, aux_sym_2416⟩ := hw K a N G G₁ G₂ hG h1 h2 hN hwt
  have aux_sym_8407 : AuxNs5388 G₁.natDegree (a * G₁.natDegree) G₁ := of_poly_lem_109 aux_sym_3055 le_rfl
  have aux_sym_6691 : AuxNs5388 G₂.natDegree (a * G₂.natDegree) G₂ := of_poly_lem_109 aux_sym_2416 le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, aux_sym_8921]
  have hg : derivative G ≠ 0 :=
    ne_zero_of_poly_lem_36 (hG ▸ h1.mul h2) (by omega) (by rw [hN]; exact hcast N (by omega) h_step_16365)
  refine ⟨hg, ?_⟩
  have aux_sym_5488 : derivative G₂ ≠ 0 := ne_zero_of_poly_lem_36 h2 aux_sym_969 (hcast _ aux_sym_969 (by omega))
  have bG : AuxNs5388 N (a * N) G := by rw [hG, ← aux_sym_8921, mul_add]; exact aux_sym_8407.mul aux_sym_6691
  have aux_sym_8675 := bG.aux_lem_224
  have h_step_49953 := bG.aux_sym_3391
  have aux_sym_2759 := aux_sym_8407.aux_lem_224
  have aux_sym_3268 := aux_sym_6691.aux_lem_224
  have bu : AuxNs5388 (N - 1) (a * N) (derivative G₁ * G₂) := (aux_sym_2759.mul aux_sym_6691).mono (by omega) (by omega)
  have aux_sym_10597 : AuxNs5388 N (a * N) (derivative G₂ * aux_sym_3391 G₁ - aux_sym_3391 G₂ * derivative G₁) :=
    ((aux_sym_3268.mul aux_sym_8407.aux_sym_3391).mono (by omega) (by omega)).aux_sym_60 ((aux_sym_6691.aux_sym_3391.mul aux_sym_2759).mono (by omega) (by omega))
  have h_step_49692 : AuxNs5388 (N + G₁.natDegree) (a * N + a * G₁.natDegree) (aux_decl_696 G (derivative G₁)) :=
    ((aux_sym_8675.mul aux_sym_2759.aux_sym_3391).mono (by omega) (by omega)).aux_sym_60 ((h_step_49953.mul aux_sym_2759.aux_lem_224).mono (by omega) (by omega))
  have h_step_40405 : AuxNs5388 (N + G₂.natDegree) (a * N + a * G₂.natDegree) (aux_decl_696 G (derivative G₂)) :=
    ((aux_sym_8675.mul aux_sym_3268.aux_sym_3391).mono (by omega) (by omega)).aux_sym_60 ((h_step_49953.mul aux_sym_3268.aux_lem_224).mono (by omega) (by omega))
  have h_step_1723 : 2 * a * N = a * N + a * N := by ring
  have t1 : AuxNs5388 (2 * N) (2 * a * N) (derivative G₁ * derivative G₂ *
      (derivative G₂ * aux_sym_3391 G₁ - aux_sym_3391 G₂ * derivative G₁)) := ((aux_sym_2759.mul aux_sym_3268).mul aux_sym_10597).mono (by omega) (by omega)
  have t2 : AuxNs5388 (2 * N) (2 * a * N) (derivative G₂ * aux_decl_696 G (derivative G₁)) :=
    (aux_sym_3268.mul h_step_49692).mono (by omega) (by omega)
  have aux_sym_9222 : AuxNs5388 (2 * N) (2 * a * N) (derivative G₁ * aux_decl_696 G (derivative G₂)) :=
    (aux_sym_2759.mul h_step_40405).mono (by omega) (by omega)
  have aux_sym_2567 : AuxNs5388 (2 * N) (2 * a * N) (-(2 * (derivative G₁ * derivative G₂ *
      (derivative G₂ * aux_sym_3391 G₁ - aux_sym_3391 G₂ * derivative G₁))) + derivative G₂ * aux_decl_696 G (derivative G₁) -
        derivative G₁ * aux_decl_696 G (derivative G₂)) := by
    have h_step_20771 := t1.add t1
    rw [← two_mul] at h_step_20771
    exact (h_step_20771.aux_sym_191.add t2).aux_sym_60 aux_sym_9222
  have hR := of_poly_lem_173 G₁ G₂
  rw [← hG] at hR
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, aux_sym_3268.aux_sym_191.mono (by omega) (by omega),
      (aux_sym_6691.of_poly_lem_183 _).mono (by omega) (by omega), ?_, Or.inl (neg_ne_zero.mpr aux_sym_5488)⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    exact Or.inl ⟨_, _, bu, aux_sym_2567, hR, Or.inr hex⟩

end CharP

section CharZero

theorem aux_lem_7076 : polyAlgHomDef_18 := by
  intro hk L _ _ N G h_step_16576 hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective (fun u : L[X][X] => u.map (mapRingHom ι)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := h_step_16576.map _
  have h_step_16038 : (G.map (mapRingHom ι)).natDegree = N := by rw [h_step_16576.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    ne_zero_of_poly_lem_36 hmb (by omega) (by rw [h_step_16038]; exact_mod_cast (by omega : N ≠ 0))
  have aux_sym_4448 : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [h_step_16038])
  constructor
  · intro u w hu hR
    have hRb := of_poly_ring_hom_lem_26 ι hR
    obtain ⟨aux_sym_3044, hcb⟩ := hk (AlgebraicClosure L) (G.map (mapRingHom ι)) (u.map (mapRingHom ι)) hmb hirr
      ⟨w.map (mapRingHom ι), hRb⟩
    have aux_sym_6647 : u.map (mapRingHom ι) - C (C aux_sym_3044) * derivative (G.map (mapRingHom ι)) = 0 := by
      refine eq_zero_of_dvd_of_natDegree_lt hcb ?_
      rw [h_step_16038]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le ((natDegree_map_le).trans hu)
        ((natDegree_C_mul_le _ _).trans aux_sym_4448))) (by omega)
    have h_step_54951 : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, h_step_16576.coeff_natDegree, one_mul]
    have aux_sym_8282 := congrArg (fun q => (q.coeff (N - 1)).coeff 0) (sub_eq_zero.mp aux_sym_6647)
    rw [coeff_map, coe_mapRingHom, coeff_map, coeff_C_mul, derivative_map, coeff_map, h_step_54951, coe_mapRingHom,
      Polynomial.map_natCast, coeff_C_mul, natCast_coeff_zero] at aux_sym_8282
    have aux_sym_6804 : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have h_step_44413 : aux_sym_3044 = ι c := by
      rw [map_div₀, aux_sym_8282, map_natCast]
      exact (mul_div_cancel_right₀ aux_sym_3044 (by exact_mod_cast (by omega : N ≠ 0))).symm
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      show u.map (mapRingHom ι) = (C (C c) * derivative G).map (mapRingHom ι)
      rw [Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, Polynomial.map_C, ← h_step_44413, ← derivative_map]
      exact sub_eq_zero.mp aux_sym_6647
    refine ⟨?_, c, hu'⟩
    unfold polyDef_18 at hR
    rw [hu', eq_of_poly_lem_41] at hR
    have h0 : G * w = 0 := by rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left h_step_16576.ne_zero
  · intro x y hy hxy
    have h_step_20495 : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      have := congrArg (Polynomial.map (mapRingHom ι)) hxy
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero] using this
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination h_step_20495⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y.map (mapRingHom ι) = 0 :=
        eq_zero_of_dvd_of_natDegree_lt h (by rw [h_step_16038]; exact lt_of_le_of_lt natDegree_map_le hy)
      have h_step_2737 : y = 0 := hinj (by simpa using hy0)
      rw [h_step_2737, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right h_step_16576.ne_zero, h_step_2737⟩
    · exfalso
      have := natDegree_le_of_dvd h hgb
      omega

end CharZero

end aux_sym_5167.D
