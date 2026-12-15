module
public import Proofs.ArtinGalois.CurveReductionDefsArtinGaloisNs3148
public import Proofs.ArtinGalois.CurveReductionCoeffSumEq

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, CoreArithmeticNs2252 (k o) (K o)] {σ : WittSubspaceNs8}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.CoreArithmeticStepNs2 → B[X][Y]}

namespace WittSubspaceNs8

omit [∀ o, CharZero (k o)] in
private theorem sum_eq_lem_504 {R : Type} [CommRing R] (N' : σ.CoreArithmeticStepNs2 → R[X][Y]) (M : Fin 2 → R[X][Y]) {d : ℕ}
    (T : Fin 2 × CoreArithmeticStruct2 d → R) :
    ∑ l : Fin 2 × CoreArithmeticStruct2 d, T l • (σ.coreArithmeticDef_1896 N' (σ.base l.1) d
        (monomial l.2.1.2.val (monomial l.2.1.1.val 1)) * M l.1) =
      ∑ b, σ.coreArithmeticDef_1896 N' (σ.base b) d (polynomial_rings_eq_lem_4146 fun q => T (b, q)) * M b := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [core_arithmetic_prop_of_sum_lem_10, coreArithmeticDef_1896, sum_mem_lem_200, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_assoc]
  rfl

omit [∀ o, CharZero (k o)] in
private theorem artin_galois_eq_lem_4936 {F L : Type} [Field F] [Field L] [Algebra F L] {x y : L}
    {G' : σ.Γ → F[X][Y]} {N' : σ.CoreArithmeticStepNs2 → F[X][Y]} (h : σ.ArtinGaloisNs640 x y G' N') (c : σ.Γ) (j : Fin 3) :
    σ.artinGaloisDef_798 x y G' N' c j / σ.artinGaloisDef_798 x y G' N' c 0 * aevalAeval x y (N' (σ.s c 0)) =
      aevalAeval x y (N' (σ.s c j)) := by
  have h1 := h.deriv_ne_zero_lem_48.2.2
  have h2 : aevalAeval x y (N' (σ.s c 0)) ≠ 0 := by
    intro e
    apply h.ne_zero c
    simp only [artinGaloisDef_798, artinGaloisDef_1272, derivDef_126, e, zero_div]
  simp only [artinGaloisDef_798, artinGaloisDef_1272, derivDef_126]
  field_simp

omit [∀ o, CharZero (k o)] in
private theorem artin_galois_eq_lem_726 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {G' : σ.Γ → R[X][Y]}
    {N' : σ.CoreArithmeticStepNs2 → R[X][Y]} {c : σ.Γ} {w : ℕ} {u u' : R[X][Y]} (hT : σ.PolynomialRingsNs66 G' N' c w u u') :
    σ.PolynomialRingsNs66 (fun c => (G' c).map (mapRingHom f)) (fun s => (N' s).map (mapRingHom f)) c w
      (u.map (mapRingHom f)) (u'.map (mapRingHom f)) := by
  have := Polynomial.map_dvd (mapRingHom f) hT
  simpa only [PolynomialRingsNs66, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, derivative_map,
    polynomial_rings_eq_lem_2518, polynomial_rings_eq_lem_6674, polynomial_rings_eq_lem_724] using this

omit [∀ o, CharZero (k o)] [∀ o, IsAlgClosed (k o)] in
private theorem artin_galois_prop_lem_496 (hB : MatrixLinearHelpersNs ev) {G' : σ.Γ → B[X][Y]} {N' : σ.CoreArithmeticStepNs2 → B[X][Y]} {c : σ.Γ}
    {w : ℕ} {u u' : B[X][Y]} (hG : (G' σ.polynomial_rings_eq_lem_6236).Monic)
    (h : ∀ o, σ.PolynomialRingsNs66 (fun c => (G' c).map (mapRingHom (ev o))) (fun s => (N' s).map (mapRingHom (ev o))) c
      w (u.map (mapRingHom (ev o))) (u'.map (mapRingHom (ev o)))) :
    σ.PolynomialRingsNs66 G' N' c w u u' := by
  refine hB.discr_finrank_dvd_lem hG fun o => ?_
  have := h o
  simpa only [PolynomialRingsNs66, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, derivative_map,
    polynomial_rings_eq_lem_2518, polynomial_rings_eq_lem_6674, polynomial_rings_eq_lem_724] using this

omit [∀ o, CharZero (k o)] in
private theorem artin_galois_eq_lem_3842 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (a : Fin (n + 1) × Fin (n - 1)) : (polynomial_rings_prop_lem_984 R n a).map (mapRingHom f) = polynomial_rings_prop_lem_984 S n a := by
  simp [polynomial_rings_prop_lem_984]

theorem ArtinGaloisNs3148.convex_measure_exists_lem_48 (h : σ.ArtinGaloisNs3148 ev ξ υ G N) (hB : MatrixLinearHelpersNs ev) :
    ∃ u : Fin 2 → B[X][Y], (∀ j, σ.IsArtinGaloisMemPred4 ev ξ υ G 40 (u j)) ∧
      G σ.polynomial_rings_eq_lem_6236 ∣ N (σ.s (σ.base 1) 0) ^ 19 - (u 0 * N (σ.s σ.polynomial_rings_eq_lem_6236 0) ^ 9 +
        u 1 * (N (σ.s σ.polynomial_rings_eq_lem_6236 0) ^ 8 * derivative (G σ.polynomial_rings_eq_lem_6236) ^ (4 * σ.coreArithmeticDef_362))) := by
  obtain ⟨u, hu, hdvd⟩ := h.witt_subspace_prop_of_mvpoly_poly_lem_60 hB (J := Fin 2) (w := fun _ => 40) (fun _ => by norm_num)
    (N (σ.s (σ.base 1) 0) ^ 19)
    ![N (σ.s σ.polynomial_rings_eq_lem_6236 0) ^ 9, N (σ.s σ.polynomial_rings_eq_lem_6236 0) ^ 8 * derivative (G σ.polynomial_rings_eq_lem_6236) ^ (4 * σ.coreArithmeticDef_362)]
    fun o => by
      obtain ⟨α, hα, γ, hγ, e⟩ := (h o).convex_measure_exists_lem_48
      refine ⟨![α, γ], fun j => by fin_cases j <;> assumption, ?_⟩
      have hy := (h o).nat_deg_eq_lem_198.deriv_ne_zero_lem_48.2.2
      simp only [artinGaloisDef_798, artinGaloisDef_1272, derivDef_126] at e hy
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.map_pow, Polynomial.map_mul, map_pow, map_mul, derivative_map] at e hy ⊢
      set y := aevalAeval (ξ o) (υ o) ((derivative (G σ.polynomial_rings_eq_lem_6236)).map (mapRingHom (ev o)))
      have e2 : aevalAeval (ξ o) (υ o) ((N (σ.s (σ.base 1) 0)).map (mapRingHom (ev o))) ^ 19 =
          (y ^ (4 * σ.coreArithmeticDef_362)) ^ 19 * (α * (aevalAeval (ξ o) (υ o) ((N (σ.s σ.polynomial_rings_eq_lem_6236 0)).map
            (mapRingHom (ev o))) / y ^ (4 * σ.coreArithmeticDef_362)) ^ 9 + γ * (aevalAeval (ξ o) (υ o)
            ((N (σ.s σ.polynomial_rings_eq_lem_6236 0)).map (mapRingHom (ev o))) / y ^ (4 * σ.coreArithmeticDef_362)) ^ 8) := by
        rw [← e, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hy))]
      rw [e2]
      field_simp
      ring
  refine ⟨u, hu, ?_⟩
  convert hdvd using 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem ArtinGaloisNs3148.convex_measure_eq_lem_3720 (h : σ.ArtinGaloisNs3148 ev ξ υ G N) (hB : MatrixLinearHelpersNs ev)
    (hN : ∀ s, ArtinGaloisNs2758 (σ.wt s * σ.coreArithmeticDef_362 ^ 2) (N s)) (hinf : σ.IsDerivAbsDvdPred G N) :
    ∃ x : σ.AbsVariant6 → B, Core x ∧ mvpolyPolyDef_636 x = G ∧ coreArithmeticDef_2572 x = N := by
  classical
  have h_step_hyp_18768 := fun c => h.coeff_le_lem_2 hB c
  have hreg : ∀ s, σ.IsArtinGaloisMemPred4 ev ξ υ G (σ.wt s) (N s) := fun s => ⟨hN s, fun o => (h o).mem s⟩
  choose h_step_hyp_29910 h_step_hyp_37954 using fun c s => h.polynomial_rings_exists_lem_30 hB c (σ.matrix_linear_lt_lem_62 s) (hreg s)
  let mvpolyPolyDef_1084 : ∀ c s, CoreArithmeticStruct2 (σ.wt s * σ.coreArithmeticDef_362 ^ 2) → B := fun c s =>
    if c = σ.polynomial_rings_eq_lem_6236 then coeffDef_94 _ (N s) else h_step_hyp_29910 c s
  have h_step_hyp_58628 : ∀ s, polynomial_rings_eq_lem_4146 (mvpolyPolyDef_1084 σ.polynomial_rings_eq_lem_6236 s) = N s := fun s => by
    simp only [mvpolyPolyDef_1084, ↓reduceIte]
    exact core_arithmetic_eq_of_coeff_lem_8 (hN s)
  have hT : ∀ c s, σ.PolynomialRingsNs66 G N c (σ.wt s) (N s) (polynomial_rings_eq_lem_4146 (mvpolyPolyDef_1084 c s)) := by
    intro c s
    by_cases hc : c = σ.polynomial_rings_eq_lem_6236
    · rw [hc, h_step_hyp_58628]
      exact artin_galois_prop_lem_496 hB (h_step_hyp_18768 _).1 fun o => ((h o).nat_deg_eq_lem_198.artin_galois_iff_lem_452 σ.polynomial_rings_eq_lem_6236 _
        ((hN s).map _)).2 ((h o).nat_deg_eq_lem_198.artin_galois_eq_lem_10304 _ _).symm
    · simp only [mvpolyPolyDef_1084, hc, ↓reduceIte]
      exact h_step_hyp_37954 c s
  have zmodDef_48 : ∀ o c s, σ.artinGaloisDef_1272 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) (σ.wt s)
      ((N s).map (mapRingHom (ev o))) = σ.artinGaloisDef_1016 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
        (fun s => (N s).map (mapRingHom (ev o))) c (σ.wt s) ((polynomial_rings_eq_lem_4146 (mvpolyPolyDef_1084 c s)).map (mapRingHom (ev o))) :=
    fun o c s => ((h o).nat_deg_eq_lem_198.artin_galois_iff_lem_452 c _ ((core_arithmetic_eq_lem_2872 _).map _)).1 (artin_galois_eq_lem_726 _ (hT c s))
  have hunit : ∀ c, ∃ A : CoreArithmeticStruct2 (σ.coreArithmeticDef_362 + 8) → B, G c ∣ derivative (G c) ^ (4 * σ.coreArithmeticDef_362 + 1) -
      polynomial_rings_eq_lem_4146 (mvpolyPolyDef_1084 c (σ.s c 0)) * polynomial_rings_eq_lem_4146 A := by
    intro c
    refine hB.matrix_linear_dvd_lem (h_step_hyp_18768 c).1 (LinearMap.mulLeft B (polynomial_rings_eq_lem_4146 (mvpolyPolyDef_1084 c (σ.s c 0))))
      (fun o => LinearMap.mulLeft (k o) ((polynomial_rings_eq_lem_4146 (mvpolyPolyDef_1084 c (σ.s c 0))).map (mapRingHom (ev o))))
      (fun o q => by simp [Polynomial.map_mul]) fun o => ?_
    have e1 := zmodDef_48 o c (σ.s c 0)
    have e2 := congrArg (fun w => σ.artinGaloisDef_1016 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) c w ((polynomial_rings_eq_lem_4146 (mvpolyPolyDef_1084 c (σ.s c 0))).map (mapRingHom (ev o))))
      (σ.prop_fld_1860 c 0)
    have matrix_linear_eq_lem_9940 := congrArg (fun w => σ.artinGaloisDef_1272 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) w
      ((N (σ.s c 0)).map (mapRingHom (ev o)))) (σ.prop_fld_1860 c 0)
    obtain ⟨V, hV, h_step_hyp_42908⟩ := (h o).deriv_dvd_lem_4 c
      (u := (polynomial_rings_eq_lem_4146 (mvpolyPolyDef_1084 c (σ.s c 0))).map (mapRingHom (ev o))) (by
        simp only [artinGaloisDef_798]
        rw [← matrix_linear_eq_lem_9940, e1, e2])
    refine ⟨V, hV, ?_⟩
    simpa [Polynomial.map_pow, derivative_map] using h_step_hyp_42908
  have hirr : ∀ c, ∃ L : Fin (σ.coreArithmeticDef_362 + 1) × Fin (σ.coreArithmeticDef_362 - 1) → CoreArithmeticStruct2 (4 * σ.coreArithmeticDef_362) → B,
      CoreArithmeticNs2890 L fun a => polynomial_rings_eq_lem_1032 (G c) (derivative (G c)) (polynomial_rings_prop_lem_984 B σ.coreArithmeticDef_362 a) %ₘ G c := by
    intro c
    obtain ⟨hm, -, hG, hG'⟩ := h_step_hyp_18768 c
    refine hB.matrix_linear_eq_of_nat_deg_sum_lem hm hG'
      (fun a => (hG.polynomial_rings_eq_lem_1032 hG.mvpoly_poly_deriv_mem_lem (coeff_eq_lem_558 a)).mono ?_) fun o t ht => ?_
    · have := σ.polynomial_rings_le_lem_472
      omega
    · simp only [← core_arithmetic_eq_lem_5680, artin_galois_eq_lem_3842, ← derivative_map] at ht
      exact ((h o).artin_galois_eq_lem_7100 c).CombinatoricsGraphNs350.artin_galois_eq_zero_of_deriv_nat_deg_lem ((h o).natDegree_eq c) t ht
  have hnz : ∀ c, ∃ L : Unit → CoreArithmeticStruct2 (4 * σ.coreArithmeticDef_362 ^ 3) → B,
      CoreArithmeticNs2890 L fun _ => (N (σ.s c 0) * σ.derivDef_90 G N c) %ₘ G σ.polynomial_rings_eq_lem_6236 := by
    intro c
    obtain ⟨hm, -, -, hG'⟩ := h_step_hyp_18768 σ.polynomial_rings_eq_lem_6236
    have h4 : ∀ j, ArtinGaloisNs2758 (4 * σ.coreArithmeticDef_362 ^ 2) (N (σ.s c j)) := fun j => by
      have := hN (σ.s c j)
      rwa [σ.prop_fld_1860] at this
    refine hB.matrix_linear_eq_of_nat_deg_sum_lem hm hG'
      (fun _ => ((h4 0).mul (ArtinGaloisNs2758.coeffNatDegSumDef_20 (h4 0) (h4 1) (h4 2) (σ.coreArithmeticDef_362 - 1)
        (derivative (G c)))).mono ?_) fun o t ht => ?_
    · obtain ⟨m, hm'⟩ : ∃ m, σ.coreArithmeticDef_362 = m + 1 := ⟨σ.coreArithmeticDef_362 - 1, by have := σ.polynomial_rings_le_lem_472; omega⟩
      rw [hm', Nat.add_sub_cancel]
      exact le_of_eq (by ring)
    · have hp := (h o).nat_deg_eq_lem_198
      have h0 := hp.deriv_ne_zero_lem_48.1.polynomial_rings_iff_lem_186.2 ht
      simp only [Finset.univ_unique, Finset.sum_singleton, map_smul] at h0
      funext a
      rcases smul_eq_zero.1 h0 with h1 | h1
      · exact h1
      · exfalso
        apply ((h o).artin_galois_eq_lem_7100 c).deriv_nat_deg_ne_zero_lem
        rw [← hp.artin_galois_eq_lem_2582 c]
        simp only [artinGaloisDef_1272, derivDef_126, polynomial_rings_eq_lem_6674, ← Polynomial.map_mul, h1, zero_div]
  have hcov : ∀ b j, ∃ T : Fin 2 × CoreArithmeticStruct2 (3 * σ.coreArithmeticDef_362 + 1) → B,
      G σ.polynomial_rings_eq_lem_6236 ∣ N (σ.s (σ.base b) j) ^ (4 * σ.coreArithmeticDef_362 + 1) - ∑ b', σ.coreArithmeticDef_1896 N (σ.base b')
        (3 * σ.coreArithmeticDef_362 + 1) (polynomial_rings_eq_lem_4146 fun q => T (b', q)) *
          (N (σ.s (σ.base b') 0) * σ.derivDef_90 G N (σ.base b')) := by
    intro b j
    refine (hB.mvpoly_poly_ne_zero_of_finrank_lem_2 (κ := Unit) (fun _ => (h_step_hyp_18768 σ.polynomial_rings_eq_lem_6236).1)
      (c := fun _ => N (σ.s (σ.base b) j) ^ (4 * σ.coreArithmeticDef_362 + 1))
      (fun _ (l : Fin 2 × CoreArithmeticStruct2 (3 * σ.coreArithmeticDef_362 + 1)) => σ.coreArithmeticDef_1896 N (σ.base l.1) (3 * σ.coreArithmeticDef_362 + 1)
        (monomial l.2.1.2.val (monomial l.2.1.1.val 1)) *
        (N (σ.s (σ.base l.1) 0) * σ.derivDef_90 G N (σ.base l.1))) fun o => ?_).imp fun T hT' => ?_
    · obtain ⟨A, hA, h_step_hyp_42908⟩ := (h o).sum_dvd_lem_8 (σ.base b) j
      refine ⟨fun l => coeffDef_94 _ (A l.1) l.2, fun _ => ?_⟩
      have e := sum_eq_lem_504 (d := 3 * σ.coreArithmeticDef_362 + 1) (fun s => (N s).map (mapRingHom (ev o)))
        (fun b' => (N (σ.s (σ.base b') 0)).map (mapRingHom (ev o)) *
          σ.derivDef_90 (fun c => (G c).map (mapRingHom (ev o))) (fun s => (N s).map (mapRingHom (ev o))) (σ.base b'))
        fun l => coeffDef_94 _ (A l.1) l.2
      simp only [core_arithmetic_eq_of_coeff_lem_8 (hA _)] at e
      simp only [Polynomial.map_mul, Polynomial.map_pow, ← polynomial_rings_eq_lem_2518, ← polynomial_rings_eq_lem_6674, Polynomial.map_monomial,
        coe_mapRingHom, map_one]
      rw [e]
      exact h_step_hyp_42908
    · have := hT' ()
      rwa [sum_eq_lem_504 N (fun b' => N (σ.s (σ.base b') 0) * σ.derivDef_90 G N (σ.base b'))] at this
  have hbase : ∀ o, σ.ArtinGaloisNs640 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) := fun o => (h o).nat_deg_eq_lem_198
  have h_le_hyp_12828 : G σ.polynomial_rings_eq_lem_6236 ∣ N (σ.s σ.polynomial_rings_eq_lem_6236 1) - C X * N (σ.s σ.polynomial_rings_eq_lem_6236 0) := by
    refine hB.discr_finrank_dvd_lem (h_step_hyp_18768 _).1 fun o => ?_
    apply (hbase o).deriv_ne_zero_lem_48.1.polynomial_rings_iff_lem_186.1
    have e := artin_galois_eq_lem_4936 (hbase o) σ.polynomial_rings_eq_lem_6236 1
    have hx := (hbase o).prop_fld_1428
    simp only [artinGaloisDef_1550, artinGaloisDef_278] at hx
    rw [hx] at e
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, Polynomial.map_C, coe_mapRingHom,
      Polynomial.map_X, aevalAeval_X]
    rw [← e, sub_self]
  have h_eq_hyp_922 : G σ.polynomial_rings_eq_lem_6236 ∣ N (σ.s σ.polynomial_rings_eq_lem_6236 2) - Y * N (σ.s σ.polynomial_rings_eq_lem_6236 0) := by
    refine hB.discr_finrank_dvd_lem (h_step_hyp_18768 _).1 fun o => ?_
    apply (hbase o).deriv_ne_zero_lem_48.1.polynomial_rings_iff_lem_186.1
    have e := artin_galois_eq_lem_4936 (hbase o) σ.polynomial_rings_eq_lem_6236 2
    have hy := (hbase o).prop_fld_1776
    simp only [artinGaloisDef_428, artinGaloisDef_1564] at hy
    rw [hy] at e
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, Polynomial.map_X, aevalAeval_Y]
    rw [← e, sub_self]
  have h_mem_hyp_2504 : ∀ c, G σ.polynomial_rings_eq_lem_6236 ∣ σ.coreArithmeticDef_1896 N c σ.coreArithmeticDef_362 (G c) := by
    intro c
    refine hB.discr_finrank_dvd_lem (h_step_hyp_18768 _).1 fun o => ?_
    apply (hbase o).deriv_ne_zero_lem_48.1.polynomial_rings_iff_lem_186.1
    rw [← polynomial_rings_eq_lem_2518, core_arithmetic_eq_lem_14840 (artin_galois_eq_lem_4936 (hbase o) c 1) (artin_galois_eq_lem_4936 (hbase o) c 2)
      ((h_step_hyp_18768 c).2.2.1.map _)]
    have := ((h o).artin_galois_eq_lem_7100 c).CombinatoricsGraphNs350.aeval_eq_zero
    simp only [artinGaloisDef_278, artinGaloisDef_1564] at this
    rw [this, mul_zero]
  choose U hU using hunit
  choose MatrixLinearNs1928 h_eq_hyp_4546 using hirr
  choose CoreArithmeticNs1946 h_le_hyp_7124 using hnz
  choose sumDef_210 h_mem_hyp_1064 using hcov
  let x : σ.AbsVariant6 → B := fun v => match v with
    | .eqn c q => coeffDef_94 σ.coreArithmeticDef_362 (G c) q
    | .num c s q => mvpolyPolyDef_1084 c s q
    | .unit c q => U c q
    | .cover b j b' q => sumDef_210 b j (b', q)
    | .irred c a q => MatrixLinearNs1928 c a q
    | .nonzero c q => CoreArithmeticNs1946 c () q
  have hE : mvpolyPolyDef_636 x = G :=
    funext fun c => core_arithmetic_eq_of_coeff_lem_16 (h_step_hyp_18768 c).2.1 (h_step_hyp_18768 c).2.2.1
  have h_le_hyp_4398 : coreArithmeticDef_2572 x = N := funext h_step_hyp_58628
  have h_mem_hyp_680 : mvpolyPolyDef_326 x = G σ.polynomial_rings_eq_lem_6236 := congrFun hE _
  refine ⟨x, ⟨fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, fun c => ?_, fun c s => ?_, fun b j => ?_, ?_⟩,
    hE, h_le_hyp_4398⟩
  · rw [hE]
    exact h_eq_hyp_4546 c
  · rw [hE]
    exact dvd_sub_comm.1 (hU c)
  · rw [hE, h_le_hyp_4398, h_mem_hyp_680]
    exact h_le_hyp_7124 c
  · rw [h_le_hyp_4398, h_mem_hyp_680]
    exact h_le_hyp_12828
  · rw [h_le_hyp_4398, h_mem_hyp_680]
    exact h_eq_hyp_922
  · rw [hE, h_le_hyp_4398, h_mem_hyp_680]
    exact h_mem_hyp_2504 c
  · rw [hE, h_le_hyp_4398]
    exact hT c s
  · rw [hE, h_le_hyp_4398, h_mem_hyp_680]
    exact h_mem_hyp_1064 b j
  · rw [hE, h_le_hyp_4398]
    exact hinf

omit [∀ o, IsAlgClosed (k o)] [∀ o, CoreArithmeticNs2252 (k o) (K o)] [∀ o, CharZero (k o)] in
theorem ArtinGaloisNs3148.artin_galois_prop_of_lin_indep_lem_8 {x : σ.AbsVariant6 → B} (h : σ.ArtinGaloisNs3148 ev ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x))
    (hB : MatrixLinearHelpersNs ev) {α : Type} [Fintype α] [DecidableEq α] {w d : ℕ} {f : α → σ.CoreArithmeticStepNs2} (hf : ∀ a, σ.wt (f a) = w)
    (hd : w * σ.coreArithmeticDef_362 ^ 2 ≤ d)
    (hind : ∀ o, LinearIndependent (k o) fun a => σ.artinGaloisDef_856 ev ξ υ (mvpolyPolyDef_636 x) o w (coreArithmeticDef_2572 x (f a))) :
    ∃ L : α → CoreArithmeticStruct2 d → B, PolynomialRingsNs88 x f L := by
  obtain ⟨hm, -, -, hd'⟩ := h.coeff_le_lem_2 hB σ.polynomial_rings_eq_lem_6236
  refine hB.matrix_linear_eq_of_nat_deg_sum_lem hm hd' (fun a => (polynomial_rings_prop_lem_674 x _ _).mono (by rw [hf a]; exact hd))
    fun o t ht => ?_
  have hp := (h o).nat_deg_eq_lem_198.deriv_ne_zero_lem_48
  have key := (hp.1.artin_galois_iff_lem_128 hp.2.1 σ.coreArithmeticDef_362 w
    (∑ a, t a • (coreArithmeticDef_2572 x (f a)).map (mapRingHom (ev o))) 0).2 (by simpa using ht)
  rw [sum_mem_lem_470] at key
  funext a
  refine Fintype.linearIndependent_iff.1 (hind o) t ?_ a
  simpa [artinGaloisDef_856, artinGaloisDef_1272, derivDef_126] using key

end WittSubspaceNs8

end Arithmetic2.CurveReduction
