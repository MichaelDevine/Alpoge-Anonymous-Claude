module
public import Proofs.NumberField.NumberFieldMvpolyPoly53
public import Proofs.Polynomial.PolyRingHomSubalgebra
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq14

@[expose] public section

noncomputable section

open Polynomial NumberField
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs2579

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem ring_hom_lem_12 : AuxNs2235 fun o => (aux_sym_42 o : AuxNs2579 F H →+* F o) := by
  intro r hr
  exact Subtype.ext (funext hr)

private theorem aux_lem_2403 (P D : (AuxNs2579 F H)[X]) (s : Ω → ℕ) (i : ℕ) :
    (fun o => (X ^ s o * (C (D.map (aux_sym_42 o)).leadingCoeff⁻¹ * P.map (aux_sym_42 o))).coeff i) ∈
      AuxNs2579 F H := by
  refine aux_mem_lem_2311 (α := Fin (P.natDegree + 1) × Fin (D.natDegree + 1))
    (fun aux_sym_1303 => ⟨fun o => (P.coeff aux_sym_1303.1).1 o * ((D.coeff aux_sym_1303.2).1 o)⁻¹,
      (AuxNs2579 F H).mul_mem (P.coeff aux_sym_1303.1).2 (aux_lem_242 (D.coeff aux_sym_1303.2).2)⟩) fun o => ?_
  rw [coeff_X_pow_mul', coeff_C_mul, coeff_map]
  split_ifs with h
  · by_cases hk : i - s o ≤ P.natDegree
    · refine Or.inr ⟨(⟨i - s o, Nat.lt_succ_of_le hk⟩,
        ⟨(D.map (aux_sym_42 o)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩), ?_⟩
      rw [leadingCoeff, coeff_map, mul_comm]
      rfl
    · exact Or.inl (by rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk), map_zero, mul_zero])
  · exact Or.inl rfl

private theorem poly_le_lem_57 (P : (AuxNs2579 F H)[X]) (o : Ω) (s : ℕ) (a : F o) :
    (X ^ s * (C a * P.map (aux_sym_42 o))).natDegree ≤ s + P.natDegree :=
  natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le _) ((natDegree_C_mul_le _ _).trans natDegree_map_le))

private theorem poly_lem_36 {K : Type} [Field K] {p : K[X]} (hp : p ≠ 0) {N : ℕ} (hN : p.natDegree ≤ N) :
    AuxNs5820 N (X ^ (N - p.natDegree) * (C p.leadingCoeff⁻¹ * p)) := by
  have hc : p.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 hp)
  have hm : (C p.leadingCoeff⁻¹ * p).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hp))
  refine of_poly_lem_180 ((monic_X_pow _).mul hm) ?_
  rw [(monic_X_pow _).natDegree_mul hm, natDegree_X_pow, natDegree_C_mul hc]
  omega

theorem aux_lem_5079 (D P : (AuxNs2579 F H)[X]) (hD : ∀ o, D.map (aux_sym_42 o) ≠ 0) (Q : ∀ o, (F o)[X])
    (hQ : ∀ o, Q o * D.map (aux_sym_42 o) = P.map (aux_sym_42 o)) :
    ∃ q : (AuxNs2579 F H)[X], ∀ o, q.map (aux_sym_42 o) = Q o := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (aux_sym_42 o)).natDegree
  have h_step_17782 : ∀ o, AuxNs5820 D.natDegree (X ^ s o * (C (D.map (aux_sym_42 o)).leadingCoeff⁻¹ * D.map (aux_sym_42 o))) :=
    fun o => poly_lem_36 (hD o) natDegree_map_le
  obtain ⟨D', -, hD'⟩ := aux_lem_6329
    (fun o => X ^ s o * (C (D.map (aux_sym_42 o)).leadingCoeff⁻¹ * D.map (aux_sym_42 o))) _ (fun o => (h_step_17782 o).2)
    (aux_lem_2403 D D s)
  obtain ⟨P', -, hP'⟩ := aux_lem_6329
    (fun o => X ^ s o * (C (D.map (aux_sym_42 o)).leadingCoeff⁻¹ * P.map (aux_sym_42 o))) (D.natDegree + P.natDegree)
    (fun o => (poly_le_lem_57 P o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (aux_lem_2403 P D s)
  have h_step_16576 : AuxNs5820 D.natDegree D' := ring_hom_lem_12.of_poly_lem_288 fun o => by
    rw [hD']
    exact h_step_17782 o
  refine ⟨P' /ₘ D', fun o => ?_⟩
  rw [map_divByMonic _ h_step_16576.aux_decl_332, hD', hP', ← hQ o,
    show ∀ a b c d : (F o)[X], a * (b * (c * d)) = a * (b * d) * c from fun _ _ _ _ => by ring,
    mul_divByMonic_cancel_left _ (h_step_17782 o).aux_decl_332]

theorem poly_exists_lem_10 (D : (AuxNs2579 F H)[X]) (hD : ∀ o, D.map (aux_sym_42 o) ≠ 0) :
    ∃ l : (AuxNs2579 F H)[X], AuxNs6744 D.natDegree l D := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (aux_sym_42 o)).natDegree
  obtain ⟨l, -, hl⟩ := aux_lem_6329
    (fun o => X ^ s o * (C (D.map (aux_sym_42 o)).leadingCoeff⁻¹ * (1 : (AuxNs2579 F H)[X]).map (aux_sym_42 o)))
    (D.natDegree + (1 : (AuxNs2579 F H)[X]).natDegree)
    (fun o => (poly_le_lem_57 1 o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (aux_lem_2403 1 D s)
  refine ⟨l, ring_hom_lem_12.of_poly_lem_214 fun o => ?_⟩
  unfold AuxNs6744
  rw [hl, Polynomial.map_one, mul_one, mul_assoc]
  exact (poly_lem_36 (hD o) natDegree_map_le).1

private theorem poly_ne_zero_lem_15 {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
    {x y : ∀ o, K o} {n : ℕ} {G : (AuxNs2579 F H)[X][Y]} (hG : AuxNs5820 n G)
    (hxy : ∀ o, AuxNs2547 (x o) (y o) (G.map (mapRingHom (aux_sym_42 o)))) (D : (AuxNs2579 F H)[X][Y])
    (hD : ∀ o, aevalAeval (x o) (y o) (D.map (mapRingHom (aux_sym_42 o))) ≠ 0) (o : Ω) :
    (resultant G D n D.natDegree).map (aux_sym_42 o) ≠ 0 := by
  have := (hxy o).aux_lem_142
  have hnorm := (hxy o).poly_norm_lem_3 (D.map (mapRingHom (aux_sym_42 o))) natDegree_map_le
  rw [(hG.map _).poly_eq_lem_2, resultant_map_map, coe_mapRingHom] at hnorm
  intro h0
  rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm
  exact hD o hnorm

theorem aux_eq_lem_3416 {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o} {n : ℕ}
    (hn : 0 < n) {G : (AuxNs2579 F H)[X][Y]} (hG : AuxNs5820 n G)
    (hxy : ∀ o, AuxNs2547 (x o) (y o) (G.map (mapRingHom (aux_sym_42 o)))) (D E : (AuxNs2579 F H)[X][Y])
    (hD : ∀ o, aevalAeval (x o) (y o) (D.map (mapRingHom (aux_sym_42 o))) ≠ 0) (Q : ∀ o, (F o)[X][Y])
    (aux_sym_8921 : ∀ o, (Q o).degree < n)
    (hQ : ∀ o, aevalAeval (x o) (y o) (Q o * D.map (mapRingHom (aux_sym_42 o)) - E.map (mapRingHom (aux_sym_42 o))) = 0) :
    ∃ q : (AuxNs2579 F H)[X][Y], ∀ o, q.map (mapRingHom (aux_sym_42 o)) = Q o := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G D hG.2 le_rfl (Or.inl hn.ne')
  have hr := poly_ne_zero_lem_15 hG hxy D hD
  have key : ∀ o, Q o * C ((resultant G D n D.natDegree).map (aux_sym_42 o)) =
      ((E * q) %ₘ G).map (mapRingHom (aux_sym_42 o)) := by
    intro o
    have h_step_2180 : (G.map (mapRingHom (aux_sym_42 o))).Monic := (hG.map _).aux_decl_332
    rw [map_modByMonic _ hG.aux_decl_332]
    refine sub_eq_zero.1 ((hxy o).eq_zero_of_poly_lem_7 ?_ ?_)
    · rw [(hG.map _).poly_eq_lem_2]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul_C (hr o)]
        exact aux_sym_8921 o
      · exact (degree_modByMonic_lt _ h_step_2180).trans_eq
          (by rw [degree_eq_natDegree h_step_2180.ne_zero, (hG.map _).poly_eq_lem_2])
    · have h_step_41509 := (hxy o).aeval_eq_zero
      have h_step_17208 := hQ o
      have hB := congrArg (fun u => aevalAeval (x o) (y o) (u.map (mapRingHom (aux_sym_42 o)))) hpq
      have aux_sym_3024 := congrArg (aevalAeval (x o) (y o))
        (modByMonic_add_div ((E * q).map (mapRingHom (aux_sym_42 o))) (G.map (mapRingHom (aux_sym_42 o))))
      simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_add, map_mul, map_sub, h_step_41509, zero_mul,
        add_zero, zero_add, coe_mapRingHom] at hB aux_sym_3024 h_step_17208 ⊢
      rw [aux_sym_3024]
      linear_combination (aevalAeval (x o) (y o) (q.map (mapRingHom (aux_sym_42 o)))) * h_step_17208 -
        (aevalAeval (x o) (y o) (Q o)) * hB
  have h_step_36023 : ∀ j, ∃ aux_sym_9685 : (AuxNs2579 F H)[X], ∀ o, aux_sym_9685.map (aux_sym_42 o) = (Q o).coeff j := fun j =>
    aux_lem_5079 _ (((E * q) %ₘ G).coeff j) hr (fun o => (Q o).coeff j) fun o => by
      have := congrArg (fun u => u.coeff j) (key o)
      simpa [coeff_mul_C, coeff_map] using this
  choose aux_sym_9685 h_step_12684 using h_step_36023
  refine ⟨∑ j ∈ Finset.range n, monomial j (aux_sym_9685 j), fun o => Polynomial.ext fun j => ?_⟩
  simp only [Polynomial.map_sum, Polynomial.map_monomial, finsetSum_coeff, coeff_monomial, coe_mapRingHom, h_step_12684,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hj
  · rfl
  · exact (coeff_eq_zero_of_degree_lt ((aux_sym_8921 o).trans_le (by exact_mod_cast not_lt.1 hj))).symm

private theorem of_poly_ring_hom_lem_17 {k K : Type} [Field k] [Field K] (ι : k →+* K) (p : k[X]) {r : k[X]}
    (hr : r ≠ 0) {s : K} (hs : ∀ χ : k[X], χ.Monic → χ.eval₂ ι s ≠ 0) :
    IsCoprime (p.map ι - C s) (r.map ι) := by
  have := (AdjoinRoot.powerBasis hr).finite
  obtain ⟨χ, h_step_50931, hχ⟩ := IsIntegral.of_finite k (AdjoinRoot.mk r p)
  obtain ⟨u, hu⟩ : r ∣ χ.comp p := by
    rw [← AdjoinRoot.mk_eq_zero, comp, hom_eval₂]
    exact hχ
  have h_step_34844 : (mapRingHom ι).comp C = C.comp ι := RingHom.ext fun a => by simp
  have e1 : (χ.map (C.comp ι)).eval (p.map ι) = r.map ι * u.map ι := by
    rw [eval_map, ← Polynomial.map_mul, ← hu, comp, ← coe_mapRingHom, hom_eval₂, h_step_34844]
  have e2 : (χ.map (C.comp ι)).eval (C s) = C (χ.eval₂ ι s) := by
    rw [eval_map, hom_eval₂]
  obtain ⟨d, hd⟩ := sub_dvd_eval_sub (p.map ι) (C s) (χ.map (C.comp ι))
  rw [e1, e2] at hd
  have hc : C (χ.eval₂ ι s)⁻¹ * C (χ.eval₂ ι s) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (hs χ h_step_50931), C_1]
  exact ⟨-(C (χ.eval₂ ι s)⁻¹ * d), C (χ.eval₂ ι s)⁻¹ * u.map ι, by
    linear_combination (C (χ.eval₂ ι s)⁻¹) * hd + hc⟩

private theorem poly_ne_zero_lem_21 {k : Type} [Field k] {p r : k[X]} {m d : ℕ} (hm : 0 < m)
    (hp : AuxNs5820 m p) (hr : r ≠ 0) (hd : r.natDegree ≤ d) {c e : k} (hc : c ≠ 0) :
    resultant (p.map C - C (C c * X + C e)) (r.map C) m d ≠ 0 := by
  set f : k[X][X] := p.map C - C (C c * X + C e)
  have hf : AuxNs5820 m f := by
    refine ⟨?_, (natDegree_sub_le_of_le (natDegree_map_le.trans hp.2) (natDegree_C _).le).trans
      (max_le le_rfl (Nat.zero_le _))⟩
    rw [coeff_sub, coeff_map, hp.1, map_one, coeff_C_of_ne_zero hm.ne', sub_zero]
  have hrd : (r.map C).natDegree = r.natDegree := natDegree_map_eq_of_injective C_injective _
  obtain ⟨j, rfl⟩ : ∃ j, d = (r.map C).natDegree + j := ⟨d - r.natDegree, by omega⟩
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hf.1, one_pow, one_mul]
  set ψ := algebraMap k[X] (FractionRing k[X])
  have hψ : Function.Injective ψ := IsFractionRing.injective _ _
  have hfm : (f.map ψ).natDegree = m := (hf.map ψ).poly_eq_lem_2
  have hrm : ((r.map C).map ψ).natDegree = (r.map C).natDegree := natDegree_map_eq_of_injective hψ _
  have hcop : IsCoprime (f.map ψ) ((r.map C).map ψ) := by
    have h1 : f.map ψ = p.map (ψ.comp C) - C (ψ (C c * X + C e)) := by
      simp only [f, Polynomial.map_sub, Polynomial.map_map, map_C]
    have h2 : (r.map C).map ψ = r.map (ψ.comp C) := Polynomial.map_map _ _ _
    rw [h1, h2]
    refine of_poly_ring_hom_lem_17 _ p hr fun χ hχ h0 => hχ.ne_zero ?_
    rw [← hom_eval₂, ← comp, map_eq_zero_iff _ hψ] at h0
    have hX : (C c * X + C e).comp (C c⁻¹ * (X - C e)) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, sub_add_cancel]
    rw [← comp_X (p := χ), ← hX, ← comp_assoc, h0, zero_comp]
  have := resultant_ne_zero _ _ hcop
  rw [hfm, hrm, resultant_map_map] at this
  exact fun h0 => this (by rw [h0, map_zero])

theorem aux_ne_zero_lem_630 {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {G : (AuxNs2579 F H)[X][Y]} (hG : AuxNs5820 n G)
    (hxy : ∀ o, AuxNs2547 (x o) (y o) (G.map (mapRingHom (aux_sym_42 o)))) {π : (AuxNs2579 F H)[X]}
    (hπ : AuxNs5820 m π) {b ρ ρ' : AuxNs2579 F H} (hρ : ρ * ρ' = 1) (E : (AuxNs2579 F H)[X][Y])
    (hE : ∀ o, aevalAeval (x o) (y o) (E.map (mapRingHom (aux_sym_42 o))) ≠ 0) :
    ∃ (U : (AuxNs2579 F H)[X][Y]) (D : (AuxNs2579 F H)[X]), (∀ o, D.map (aux_sym_42 o) ≠ 0) ∧
      G ∣ U * E - C (D.comp (C ρ' * (π - C b))) := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G E hG.2 le_rfl (Or.inl hn.ne')
  have hr := poly_ne_zero_lem_15 hG hxy E hE
  set r := resultant G E n E.natDegree
  set h_step_54118 : (AuxNs2579 F H)[X][X] := π.map C - C (C ρ * X + C b)
  have h_step_36673 : h_step_54118.natDegree ≤ m :=
    (natDegree_sub_le_of_le (natDegree_map_le.trans hπ.2) (natDegree_C _).le).trans (max_le le_rfl (Nat.zero_le _))
  obtain ⟨a', b', -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant h_step_54118 (r.map C) h_step_36673 natDegree_map_le (Or.inl hm.ne')
  set w : (AuxNs2579 F H)[X] := C ρ' * (π - C b)
  set φ : (AuxNs2579 F H)[X][X] →+* (AuxNs2579 F H)[X] := eval₂RingHom (compRingHom w) X
  have h_step_41970 : ∀ s : (AuxNs2579 F H)[X], φ (s.map C) = s := fun s => by
    have : (compRingHom w).comp C = C := RingHom.ext fun a => by simp
    simp only [φ, coe_eval₂RingHom, eval₂_map, this, eval₂_C_X]
  have h_step_1004 : ∀ s : (AuxNs2579 F H)[X], φ (C s) = s.comp w := fun s => by
    simp [φ]
  have h_step_36650 : φ h_step_54118 = 0 := by
    have h_step_39170 : C ρ * C ρ' = (1 : (AuxNs2579 F H)[X]) := by rw [← C_mul, hρ, C_1]
    simp only [h_step_54118, map_sub, h_step_41970, h_step_1004, add_comp, mul_comp, C_comp, X_comp, w]
    linear_combination (-(π - C b)) * h_step_39170
  have hcomp : (resultant h_step_54118 (r.map C) m r.natDegree).comp w = r * φ b' := by
    have := congrArg φ hab
    rw [map_add, map_mul, map_mul, h_step_36650, zero_mul, zero_add, h_step_41970, h_step_1004] at this
    exact this.symm
  refine ⟨C (φ b') * q, resultant h_step_54118 (r.map C) m r.natDegree, fun o => ?_,
    ⟨-(C (φ b') * p), ?_⟩⟩
  · have hc : aux_sym_42 o ρ ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← map_mul, hρ, map_one])
    have e : (resultant h_step_54118 (r.map C) m r.natDegree).map (aux_sym_42 o) =
        resultant ((π.map (aux_sym_42 o)).map C - C (C (aux_sym_42 o ρ) * X + C (aux_sym_42 o b)))
          ((r.map (aux_sym_42 o)).map C) m r.natDegree := by
      rw [← coe_mapRingHom, ← resultant_map_map]
      congr 1
      · simp [h_step_54118, Polynomial.map_map, mapRingHom_comp_C]
      · simp [Polynomial.map_map, mapRingHom_comp_C]
    rw [e]
    exact poly_ne_zero_lem_21 hm (hπ.map _) (hr o) natDegree_map_le hc
  · rw [hcomp, C_mul]
    linear_combination (C (φ b')) * hpq

end AuxNs2579

end aux_sym_5167.aux_sym_3096
