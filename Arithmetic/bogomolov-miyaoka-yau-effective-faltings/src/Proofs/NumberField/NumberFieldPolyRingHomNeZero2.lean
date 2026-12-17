module
public import Proofs.Polynomial.PolyMatrixAlgHomLe
public import Proofs.NumberField.NumberFieldPolyLocalization
import all Proofs.NumberField.NumberFieldPolyLocalization

@[expose] public section

noncomputable section

open NumberField Polynomial
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

private theorem poly_ne_zero_of_ring_hom_lem {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]
    [Algebra k K] (φ : R →+* k) {x y : K} {n : ℕ} {E : R[X][Y]} (hE : AuxNs5820 n E)
    (hxy : AuxNs2547 x y (E.map (mapRingHom φ))) (Q : R[X][Y])
    (hQ : aevalAeval x y (Q.map (mapRingHom φ)) ≠ 0) :
    (resultant E Q n Q.natDegree).map φ ≠ 0 := by
  have := hxy.aux_lem_142
  have hnorm := hxy.poly_norm_lem_3 (Q.map (mapRingHom φ)) natDegree_map_le
  rw [(hE.map _).poly_eq_lem_2, resultant_map_map, coe_mapRingHom] at hnorm
  intro h0
  rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm
  exact hQ hnorm

theorem AuxStruct2.aux_ne_zero_lem_630 {R : Type} [CommRing R] (ν : AuxStruct2 R) {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {E Q : R[X][Y]} (hE : AuxNs5820 n E) {π : R[X]} (hπ : AuxNs5820 m π) {c ρ ρ' : R}
    (hρ : ρ * ρ' = 1) (hn' : n ≤ G^[i] b) (hm' : m ≤ G^[i] b) (h_step_42058 : ν.aux_sym_3472.size E ≤ G^[i] b)
    (hQ : ν.aux_sym_3472.size Q ≤ G^[i] b) (hπ' : ν.aux_decl_80.size π ≤ G^[i] b) (hc : ν.size c ≤ G^[i] b)
    (h_step_44265 : ν.size ρ ≤ G^[i] b) (h_step_49900 : ν.size ρ' ≤ G^[i] b) :
    ∃ (U : R[X][Y]) (D : R[X]), ν.aux_sym_3472.size U ≤ G^[i + 50] b ∧ ν.aux_decl_80.size D ≤ G^[i + 50] b ∧
      E ∣ U * Q - C (D.comp (C ρ' * (π - C c))) ∧
      ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (φ : R →+* k) (x y : K),
        AuxNs2547 x y (E.map (mapRingHom φ)) → aevalAeval x y (Q.map (mapRingHom φ)) ≠ 0 → D.map φ ≠ 0 := by
  have h_step_17269 : Q.natDegree ≤ G^[i] b := ν.aux_decl_80.poly_le_lem_3 hG hQ
  obtain ⟨u, v, -, -, huv, -, aux_sym_6589⟩ :=
    ν.aux_decl_80.poly_le_lem_131 hG h_step_42058 hQ hn' h_step_17269 hE.2 le_rfl (Or.inl hn.ne')
  set r := resultant E Q n Q.natDegree
  have hr : ν.aux_decl_80.size r ≤ G^[i + 5] b := ν.aux_decl_80.poly_le_lem_9 hG h_step_42058 hQ hn' h_step_17269
  set h_step_54118 : R[X][X] := π.map C - C (C ρ * X + C c)
  have h_step_48730 : h_step_54118.natDegree ≤ m :=
    (natDegree_sub_le_of_le (natDegree_map_le.trans hπ.2) (natDegree_C _).le).trans (max_le le_rfl (Nat.zero_le _))
  have aux_sym_8385 : ν.aux_decl_80.size (C ρ * X + C c) ≤ G^[i + 3] b :=
    ν.aux_decl_80.aux_sym_266 hG (ν.aux_decl_80.aux_sym_351 hG (hG.up (ν.aux_sym_7420 hG h_step_44265) (by omega)) (ν.aux_le_lem_6656 hG))
      (hG.up (ν.aux_sym_7420 hG hc) (by omega))
  have h_step_35846 : ν.aux_sym_3472.size h_step_54118 ≤ G^[i + 5] b :=
    hG.up (ν.aux_sym_3472.aux_lem_490 hG (hG.up (ν.aux_le_lem_2358 hG hπ') (by omega)) (ν.aux_decl_80.aux_sym_7420 hG aux_sym_8385)) (by omega)
  have h_step_2550 : ν.aux_sym_3472.size (r.map C) ≤ G^[i + 5] b := ν.aux_le_lem_2358 hG hr
  have hrd : r.natDegree ≤ G^[i + 5] b := ν.poly_le_lem_3 hG hr
  have h_step_21979 : m ≤ G^[i + 5] b := hG.up hm' (by omega)
  obtain ⟨a', b', -, -, hab, -, hb'⟩ :=
    ν.aux_decl_80.poly_le_lem_131 hG h_step_35846 h_step_2550 h_step_21979 hrd h_step_48730 natDegree_map_le (Or.inl hm.ne')
  have hD : ν.aux_decl_80.size (resultant h_step_54118 (r.map C) m r.natDegree) ≤ G^[i + 10] b :=
    ν.aux_decl_80.poly_le_lem_9 hG h_step_35846 h_step_2550 h_step_21979 hrd
  set w : R[X] := C ρ' * (π - C c)
  have hw : ν.aux_decl_80.size w ≤ G^[i + 2] b :=
    ν.aux_decl_80.aux_sym_351 hG (hG.up (ν.aux_sym_7420 hG h_step_49900) (by omega)) (ν.aux_decl_80.aux_lem_490 hG hπ' (ν.aux_sym_7420 hG hc))
  set ψ : R[X][X] →+* R[X] := eval₂RingHom (compRingHom w) X
  have h_step_1255 : ν.aux_decl_80.size (ψ b') ≤ G^[i + 24] b := by
    have he : ψ b' = (b'.map (compRingHom w)).eval X := by
      rw [eval_map]
      rfl
    have aux_sym_8921 : (b'.map (compRingHom w)).natDegree ≤ G^[i + 19] b :=
      natDegree_map_le.trans (hG.up (ν.aux_decl_80.poly_le_lem_3 hG hb') (by omega))
    have h_step_36023 : ∀ j, ν.aux_decl_80.size ((b'.map (compRingHom w)).coeff j) ≤ G^[i + 19] b := by
      intro j
      rw [coeff_map, coe_compRingHom_apply]
      exact ν.aux_lem_23831 hG (ν.aux_decl_80.aux_le_lem_10105 hG hb' j) (hG.up hw (by omega))
    rw [he]
    exact ν.aux_decl_80.aux_sym_2687 hG (ν.aux_decl_80.le_of_poly_coeff_lem_19 hG aux_sym_8921 h_step_36023) (ν.aux_le_lem_6656 hG)
  have h_step_12616 : ∀ s : R[X], ψ (s.map C) = s := fun s => by
    have : (compRingHom w).comp C = C := RingHom.ext fun a => by simp
    simp only [ψ, coe_eval₂RingHom, eval₂_map, this, eval₂_C_X]
  have h_step_43690 : ∀ s : R[X], ψ (C s) = s.comp w := fun s => by
    simp [ψ]
  have h_step_27534 : ψ h_step_54118 = 0 := by
    have h_step_39170 : C ρ * C ρ' = (1 : R[X]) := by rw [← C_mul, hρ, C_1]
    simp only [h_step_54118, map_sub, h_step_12616, h_step_43690, add_comp, mul_comp, C_comp, X_comp, w]
    linear_combination (-(π - C c)) * h_step_39170
  have hcomp : (resultant h_step_54118 (r.map C) m r.natDegree).comp w = r * ψ b' := by
    have := congrArg ψ hab
    rw [map_add, map_mul, map_mul, h_step_27534, zero_mul, zero_add, h_step_12616, h_step_43690] at this
    exact this.symm
  refine ⟨C (ψ b') * v, resultant h_step_54118 (r.map C) m r.natDegree,
    hG.up (ν.aux_sym_3472.aux_sym_351 hG (i := i + 24) (ν.aux_decl_80.aux_sym_7420 hG h_step_1255) (hG.up aux_sym_6589 (by omega))) (by omega),
    hG.up hD (by omega), ⟨-(C (ψ b') * u), ?_⟩, ?_⟩
  · rw [hcomp, C_mul]
    linear_combination (C (ψ b')) * huv
  · intro k K _ _ _ φ x y hxy h_step_17208
    have hr0 : r.map φ ≠ 0 := poly_ne_zero_of_ring_hom_lem φ hE hxy Q h_step_17208
    have hc0 : φ ρ ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← map_mul, hρ, map_one])
    have e : (resultant h_step_54118 (r.map C) m r.natDegree).map φ =
        resultant ((π.map φ).map C - C (C (φ ρ) * X + C (φ c))) ((r.map φ).map C) m r.natDegree := by
      rw [← coe_mapRingHom, ← resultant_map_map]
      congr 1
      · simp [h_step_54118, Polynomial.map_map, mapRingHom_comp_C]
      · simp [Polynomial.map_map, mapRingHom_comp_C]
    rw [e]
    exact AuxNs2579.poly_ne_zero_lem_21 hm (hπ.map _) hr0 natDegree_map_le hc0

theorem AuxNs2579.poly_le_of_number_field_lem {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] {H : Ω → ℝ} (D : (AuxNs2579 F H)[X]) (hD : ∀ o, D.map (AuxNs2579.aux_sym_42 o) ≠ 0) :
    ∃ l : (AuxNs2579 F H)[X], AuxNs6744 D.natDegree l D ∧ l.natDegree ≤ D.natDegree := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (aux_sym_42 o)).natDegree
  obtain ⟨l, hl', hl⟩ := aux_lem_6329
    (fun o => X ^ s o * (C (D.map (aux_sym_42 o)).leadingCoeff⁻¹ * (1 : (AuxNs2579 F H)[X]).map (aux_sym_42 o)))
    (D.natDegree + (1 : (AuxNs2579 F H)[X]).natDegree)
    (fun o => (poly_le_lem_57 1 o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (aux_lem_2403 1 D s)
  refine ⟨l, ring_hom_lem_12.of_poly_lem_214 fun o => ?_, by simpa using hl'⟩
  unfold AuxNs6744
  rw [hl, Polynomial.map_one, mul_one, mul_assoc]
  exact (poly_lem_36 (hD o) natDegree_map_le).1

end aux_sym_5167.aux_sym_3096
