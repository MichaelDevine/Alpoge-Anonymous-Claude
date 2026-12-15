module
public import Proofs.PolynomialRings.CurveReductionPolynomialRingsNs822
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3424
public import Proofs.ArtinGalois.CurveReductionDetCardEq

@[expose] public section

noncomputable section

open Polynomial NumberField
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace PolynomialRingsNs822

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem coeff_mem_lem_72 : CoreArithmeticNs1260 fun o => (value_2 o : PolynomialRingsNs822 F H →+* F o) := by
  intro r hr
  exact Subtype.ext (funext hr)

private theorem witt_subspace_prop_lem_82 (P D : (PolynomialRingsNs822 F H)[X]) (s : Ω → ℕ) (i : ℕ) :
    (fun o => (X ^ s o * (C (D.map (value_2 o)).leadingCoeff⁻¹ * P.map (value_2 o))).coeff i) ∈
      PolynomialRingsNs822 F H := by
  refine polynomial_rings_mem_lem_540 (α := Fin (P.natDegree + 1) × Fin (D.natDegree + 1))
    (fun matrixLinearDef_184 => ⟨fun o => (P.coeff matrixLinearDef_184.1).1 o * ((D.coeff matrixLinearDef_184.2).1 o)⁻¹,
      (PolynomialRingsNs822 F H).mul_mem (P.coeff matrixLinearDef_184.1).2 (convex_measure_mem_lem_6 (D.coeff matrixLinearDef_184.2).2)⟩) fun o => ?_
  rw [coeff_X_pow_mul', coeff_C_mul, coeff_map]
  split_ifs with h
  · by_cases hk : i - s o ≤ P.natDegree
    · refine Or.inr ⟨(⟨i - s o, Nat.lt_succ_of_le hk⟩,
        ⟨(D.map (value_2 o)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩), ?_⟩
      rw [leadingCoeff, coeff_map, mul_comm]
      rfl
    · exact Or.inl (by rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk), map_zero, mul_zero])
  · exact Or.inl rfl

private theorem nat_deg_le_lem_86 (P : (PolynomialRingsNs822 F H)[X]) (o : Ω) (s : ℕ) (a : F o) :
    (X ^ s * (C a * P.map (value_2 o))).natDegree ≤ s + P.natDegree :=
  natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le _) ((natDegree_C_mul_le _ _).trans natDegree_map_le))

private theorem nat_deg_prop_lem_6 {K : Type} [Field K] {p : K[X]} (hp : p ≠ 0) {N : ℕ} (hN : p.natDegree ≤ N) :
    CoreArithmeticNs3424 N (X ^ (N - p.natDegree) * (C p.leadingCoeff⁻¹ * p)) := by
  have hc : p.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 hp)
  have hm : (C p.leadingCoeff⁻¹ * p).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hp))
  refine coeff_nat_deg_eq_lem_26 ((monic_X_pow _).mul hm) ?_
  rw [(monic_X_pow _).natDegree_mul hm, natDegree_X_pow, natDegree_C_mul hc]
  omega

theorem mvpoly_poly_ne_zero_lem_52 (D P : (PolynomialRingsNs822 F H)[X]) (hD : ∀ o, D.map (value_2 o) ≠ 0) (Q : ∀ o, (F o)[X])
    (hQ : ∀ o, Q o * D.map (value_2 o) = P.map (value_2 o)) :
    ∃ q : (PolynomialRingsNs822 F H)[X], ∀ o, q.map (value_2 o) = Q o := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (value_2 o)).natDegree
  have h_step_hyp_20100 : ∀ o, CoreArithmeticNs3424 D.natDegree (X ^ s o * (C (D.map (value_2 o)).leadingCoeff⁻¹ * D.map (value_2 o))) :=
    fun o => nat_deg_prop_lem_6 (hD o) natDegree_map_le
  obtain ⟨D', -, hD'⟩ := poly_coeff_ne_zero_of_mvpoly_lem
    (fun o => X ^ s o * (C (D.map (value_2 o)).leadingCoeff⁻¹ * D.map (value_2 o))) _ (fun o => (h_step_hyp_20100 o).2)
    (witt_subspace_prop_lem_82 D D s)
  obtain ⟨P', -, hP'⟩ := poly_coeff_ne_zero_of_mvpoly_lem
    (fun o => X ^ s o * (C (D.map (value_2 o)).leadingCoeff⁻¹ * P.map (value_2 o))) (D.natDegree + P.natDegree)
    (fun o => (nat_deg_le_lem_86 P o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (witt_subspace_prop_lem_82 P D s)
  have h_step_hyp_18768 : CoreArithmeticNs3424 D.natDegree D' := coeff_mem_lem_72.polynomial_rings_prop_lem_1958 fun o => by
    rw [hD']
    exact h_step_hyp_20100 o
  refine ⟨P' /ₘ D', fun o => ?_⟩
  rw [map_divByMonic _ h_step_hyp_18768.coeff_le_lem_2, hD', hP', ← hQ o,
    show ∀ a b c d : (F o)[X], a * (b * (c * d)) = a * (b * d) * c from fun _ _ _ _ => by ring,
    mul_divByMonic_cancel_left _ (h_step_hyp_20100 o).coeff_le_lem_2]

theorem nat_deg_prop_lem_24 (D : (PolynomialRingsNs822 F H)[X]) (hD : ∀ o, D.map (value_2 o) ≠ 0) :
    ∃ l : (PolynomialRingsNs822 F H)[X], CoreArithmeticNs3932 D.natDegree l D := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (value_2 o)).natDegree
  obtain ⟨l, -, hl⟩ := poly_coeff_ne_zero_of_mvpoly_lem
    (fun o => X ^ s o * (C (D.map (value_2 o)).leadingCoeff⁻¹ * (1 : (PolynomialRingsNs822 F H)[X]).map (value_2 o)))
    (D.natDegree + (1 : (PolynomialRingsNs822 F H)[X]).natDegree)
    (fun o => (nat_deg_le_lem_86 1 o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (witt_subspace_prop_lem_82 1 D s)
  refine ⟨l, coeff_mem_lem_72.polynomial_rings_prop_lem_1514 fun o => ?_⟩
  unfold CoreArithmeticNs3932
  rw [hl, Polynomial.map_one, mul_one, mul_assoc]
  exact (nat_deg_prop_lem_6 (hD o) natDegree_map_le).1

private theorem nat_deg_ne_zero_lem_20 {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
    {x y : ∀ o, K o} {n : ℕ} {G : (PolynomialRingsNs822 F H)[X][Y]} (hG : CoreArithmeticNs3424 n G)
    (hxy : ∀ o, ArtinGaloisNs1122 (x o) (y o) (G.map (mapRingHom (value_2 o)))) (D : (PolynomialRingsNs822 F H)[X][Y])
    (hD : ∀ o, aevalAeval (x o) (y o) (D.map (mapRingHom (value_2 o))) ≠ 0) (o : Ω) :
    (resultant G D n D.natDegree).map (value_2 o) ≠ 0 := by
  have := (hxy o).matrix_linear_eq_lem_48
  have hnorm := (hxy o).nat_deg_eq_lem_178 (D.map (mapRingHom (value_2 o))) natDegree_map_le
  rw [(hG.map _).coeff_nat_deg_eq_lem, resultant_map_map, coe_mapRingHom] at hnorm
  intro h0
  rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm
  exact hD o hnorm

theorem core_arithmetic_exists_of_deg_lem {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o} {n : ℕ}
    (hn : 0 < n) {G : (PolynomialRingsNs822 F H)[X][Y]} (hG : CoreArithmeticNs3424 n G)
    (hxy : ∀ o, ArtinGaloisNs1122 (x o) (y o) (G.map (mapRingHom (value_2 o)))) (D E : (PolynomialRingsNs822 F H)[X][Y])
    (hD : ∀ o, aevalAeval (x o) (y o) (D.map (mapRingHom (value_2 o))) ≠ 0) (Q : ∀ o, (F o)[X][Y])
    (IsPolyCoeffNatDegLePred6 : ∀ o, (Q o).degree < n)
    (hQ : ∀ o, aevalAeval (x o) (y o) (Q o * D.map (mapRingHom (value_2 o)) - E.map (mapRingHom (value_2 o))) = 0) :
    ∃ q : (PolynomialRingsNs822 F H)[X][Y], ∀ o, q.map (mapRingHom (value_2 o)) = Q o := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G D hG.2 le_rfl (Or.inl hn.ne')
  have hr := nat_deg_ne_zero_lem_20 hG hxy D hD
  have key : ∀ o, Q o * C ((resultant G D n D.natDegree).map (value_2 o)) =
      ((E * q) %ₘ G).map (mapRingHom (value_2 o)) := by
    intro o
    have h_ne_zero_hyp_72 : (G.map (mapRingHom (value_2 o))).Monic := (hG.map _).coeff_le_lem_2
    rw [map_modByMonic _ hG.coeff_le_lem_2]
    refine sub_eq_zero.1 ((hxy o).artin_galois_eq_zero_of_deg_nat_deg_lem_2 ?_ ?_)
    · rw [(hG.map _).coeff_nat_deg_eq_lem]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul_C (hr o)]
        exact IsPolyCoeffNatDegLePred6 o
      · exact (degree_modByMonic_lt _ h_ne_zero_hyp_72).trans_eq
          (by rw [degree_eq_natDegree h_ne_zero_hyp_72.ne_zero, (hG.map _).coeff_nat_deg_eq_lem])
    · have h_ne_zero_hyp_1506 := (hxy o).aeval_eq_zero
      have h_ne_zero_hyp_604 := hQ o
      have hB := congrArg (fun u => aevalAeval (x o) (y o) (u.map (mapRingHom (value_2 o)))) hpq
      have absDef_164 := congrArg (aevalAeval (x o) (y o))
        (modByMonic_add_div ((E * q).map (mapRingHom (value_2 o))) (G.map (mapRingHom (value_2 o))))
      simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_add, map_mul, map_sub, h_ne_zero_hyp_1506, zero_mul,
        add_zero, zero_add, coe_mapRingHom] at hB absDef_164 h_ne_zero_hyp_604 ⊢
      rw [absDef_164]
      linear_combination (aevalAeval (x o) (y o) (q.map (mapRingHom (value_2 o)))) * h_ne_zero_hyp_604 -
        (aevalAeval (x o) (y o) (Q o)) * hB
  have h_step_hyp_40776 : ∀ j, ∃ matrix_linear_exists_lem_1350 : (PolynomialRingsNs822 F H)[X], ∀ o, matrix_linear_exists_lem_1350.map (value_2 o) = (Q o).coeff j := fun j =>
    mvpoly_poly_ne_zero_lem_52 _ (((E * q) %ₘ G).coeff j) hr (fun o => (Q o).coeff j) fun o => by
      have := congrArg (fun u => u.coeff j) (key o)
      simpa [coeff_mul_C, coeff_map] using this
  choose matrix_linear_exists_lem_1350 h_ne_zero_hyp_424 using h_step_hyp_40776
  refine ⟨∑ j ∈ Finset.range n, monomial j (matrix_linear_exists_lem_1350 j), fun o => Polynomial.ext fun j => ?_⟩
  simp only [Polynomial.map_sum, Polynomial.map_monomial, finsetSum_coeff, coeff_monomial, coe_mapRingHom, h_ne_zero_hyp_424,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hj
  · rfl
  · exact (coeff_eq_zero_of_degree_lt ((IsPolyCoeffNatDegLePred6 o).trans_le (by exact_mod_cast not_lt.1 hj))).symm

private theorem coprime_prop_lem_22 {k K : Type} [Field k] [Field K] (ι : k →+* K) (p : k[X]) {r : k[X]}
    (hr : r ≠ 0) {s : K} (hs : ∀ χ : k[X], χ.Monic → χ.eval₂ ι s ≠ 0) :
    IsCoprime (p.map ι - C s) (r.map ι) := by
  have := (AdjoinRoot.powerBasis hr).finite
  obtain ⟨χ, h_step_hyp_57550, hχ⟩ := IsIntegral.of_finite k (AdjoinRoot.mk r p)
  obtain ⟨u, hu⟩ : r ∣ χ.comp p := by
    rw [← AdjoinRoot.mk_eq_zero, comp, hom_eval₂]
    exact hχ
  have h_lt_hyp_1426 : (mapRingHom ι).comp C = C.comp ι := RingHom.ext fun a => by simp
  have e1 : (χ.map (C.comp ι)).eval (p.map ι) = r.map ι * u.map ι := by
    rw [eval_map, ← Polynomial.map_mul, ← hu, comp, ← coe_mapRingHom, hom_eval₂, h_lt_hyp_1426]
  have e2 : (χ.map (C.comp ι)).eval (C s) = C (χ.eval₂ ι s) := by
    rw [eval_map, hom_eval₂]
  obtain ⟨d, hd⟩ := sub_dvd_eval_sub (p.map ι) (C s) (χ.map (C.comp ι))
  rw [e1, e2] at hd
  have hc : C (χ.eval₂ ι s)⁻¹ * C (χ.eval₂ ι s) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (hs χ h_step_hyp_57550), C_1]
  exact ⟨-(C (χ.eval₂ ι s)⁻¹ * d), C (χ.eval₂ ι s)⁻¹ * u.map ι, by
    linear_combination (C (χ.eval₂ ι s)⁻¹) * hd + hc⟩

private theorem core_arithmetic_ne_zero_of_nat_deg_lem {k : Type} [Field k] {p r : k[X]} {m d : ℕ} (hm : 0 < m)
    (hp : CoreArithmeticNs3424 m p) (hr : r ≠ 0) (hd : r.natDegree ≤ d) {c e : k} (hc : c ≠ 0) :
    resultant (p.map C - C (C c * X + C e)) (r.map C) m d ≠ 0 := by
  set f : k[X][X] := p.map C - C (C c * X + C e)
  have hf : CoreArithmeticNs3424 m f := by
    refine ⟨?_, (natDegree_sub_le_of_le (natDegree_map_le.trans hp.2) (natDegree_C _).le).trans
      (max_le le_rfl (Nat.zero_le _))⟩
    rw [coeff_sub, coeff_map, hp.1, map_one, coeff_C_of_ne_zero hm.ne', sub_zero]
  have hrd : (r.map C).natDegree = r.natDegree := natDegree_map_eq_of_injective C_injective _
  obtain ⟨j, rfl⟩ : ∃ j, d = (r.map C).natDegree + j := ⟨d - r.natDegree, by omega⟩
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hf.1, one_pow, one_mul]
  set ψ := algebraMap k[X] (FractionRing k[X])
  have hψ : Function.Injective ψ := IsFractionRing.injective _ _
  have hfm : (f.map ψ).natDegree = m := (hf.map ψ).coeff_nat_deg_eq_lem
  have hrm : ((r.map C).map ψ).natDegree = (r.map C).natDegree := natDegree_map_eq_of_injective hψ _
  have hcop : IsCoprime (f.map ψ) ((r.map C).map ψ) := by
    have h1 : f.map ψ = p.map (ψ.comp C) - C (ψ (C c * X + C e)) := by
      simp only [f, Polynomial.map_sub, Polynomial.map_map, map_C]
    have h2 : (r.map C).map ψ = r.map (ψ.comp C) := Polynomial.map_map _ _ _
    rw [h1, h2]
    refine coprime_prop_lem_22 _ p hr fun χ hχ h0 => hχ.ne_zero ?_
    rw [← hom_eval₂, ← comp, map_eq_zero_iff _ hψ] at h0
    have hX : (C c * X + C e).comp (C c⁻¹ * (X - C e)) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, sub_add_cancel]
    rw [← comp_X (p := χ), ← hX, ← comp_assoc, h0, zero_comp]
  have := resultant_ne_zero _ _ hcop
  rw [hfm, hrm, resultant_map_map] at this
  exact fun h0 => this (by rw [h0, map_zero])

theorem core_arithmetic_exists_lem_730 {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {G : (PolynomialRingsNs822 F H)[X][Y]} (hG : CoreArithmeticNs3424 n G)
    (hxy : ∀ o, ArtinGaloisNs1122 (x o) (y o) (G.map (mapRingHom (value_2 o)))) {π : (PolynomialRingsNs822 F H)[X]}
    (hπ : CoreArithmeticNs3424 m π) {b ρ ρ' : PolynomialRingsNs822 F H} (hρ : ρ * ρ' = 1) (E : (PolynomialRingsNs822 F H)[X][Y])
    (hE : ∀ o, aevalAeval (x o) (y o) (E.map (mapRingHom (value_2 o))) ≠ 0) :
    ∃ (U : (PolynomialRingsNs822 F H)[X][Y]) (D : (PolynomialRingsNs822 F H)[X]), (∀ o, D.map (value_2 o) ≠ 0) ∧
      G ∣ U * E - C (D.comp (C ρ' * (π - C b))) := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G E hG.2 le_rfl (Or.inl hn.ne')
  have hr := nat_deg_ne_zero_lem_20 hG hxy E hE
  set r := resultant G E n E.natDegree
  set h_eq_hyp_9476 : (PolynomialRingsNs822 F H)[X][X] := π.map C - C (C ρ * X + C b)
  have h_step_hyp_41560 : h_eq_hyp_9476.natDegree ≤ m :=
    (natDegree_sub_le_of_le (natDegree_map_le.trans hπ.2) (natDegree_C _).le).trans (max_le le_rfl (Nat.zero_le _))
  obtain ⟨a', b', -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant h_eq_hyp_9476 (r.map C) h_step_hyp_41560 natDegree_map_le (Or.inl hm.ne')
  set w : (PolynomialRingsNs822 F H)[X] := C ρ' * (π - C b)
  set φ : (PolynomialRingsNs822 F H)[X][X] →+* (PolynomialRingsNs822 F H)[X] := eval₂RingHom (compRingHom w) X
  have h_step_hyp_47476 : ∀ s : (PolynomialRingsNs822 F H)[X], φ (s.map C) = s := fun s => by
    have : (compRingHom w).comp C = C := RingHom.ext fun a => by simp
    simp only [φ, coe_eval₂RingHom, eval₂_map, this, eval₂_C_X]
  have h_ne_zero_hyp_34 : ∀ s : (PolynomialRingsNs822 F H)[X], φ (C s) = s.comp w := fun s => by
    simp [φ]
  have h_step_hyp_41532 : φ h_eq_hyp_9476 = 0 := by
    have h_le_hyp_10960 : C ρ * C ρ' = (1 : (PolynomialRingsNs822 F H)[X]) := by rw [← C_mul, hρ, C_1]
    simp only [h_eq_hyp_9476, map_sub, h_step_hyp_47476, h_ne_zero_hyp_34, add_comp, mul_comp, C_comp, X_comp, w]
    linear_combination (-(π - C b)) * h_le_hyp_10960
  have hcomp : (resultant h_eq_hyp_9476 (r.map C) m r.natDegree).comp w = r * φ b' := by
    have := congrArg φ hab
    rw [map_add, map_mul, map_mul, h_step_hyp_41532, zero_mul, zero_add, h_step_hyp_47476, h_ne_zero_hyp_34] at this
    exact this.symm
  refine ⟨C (φ b') * q, resultant h_eq_hyp_9476 (r.map C) m r.natDegree, fun o => ?_,
    ⟨-(C (φ b') * p), ?_⟩⟩
  · have hc : value_2 o ρ ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← map_mul, hρ, map_one])
    have e : (resultant h_eq_hyp_9476 (r.map C) m r.natDegree).map (value_2 o) =
        resultant ((π.map (value_2 o)).map C - C (C (value_2 o ρ) * X + C (value_2 o b)))
          ((r.map (value_2 o)).map C) m r.natDegree := by
      rw [← coe_mapRingHom, ← resultant_map_map]
      congr 1
      · simp [h_eq_hyp_9476, Polynomial.map_map, mapRingHom_comp_C]
      · simp [Polynomial.map_map, mapRingHom_comp_C]
    rw [e]
    exact core_arithmetic_ne_zero_of_nat_deg_lem hm (hπ.map _) (hr o) natDegree_map_le hc
  · rw [hcomp, C_mul]
    linear_combination (C (φ b')) * hpq

end PolynomialRingsNs822

end Arithmetic2.CurveReduction
