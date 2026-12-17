import Mathlib
import Proofs.NumberField.NumberFieldMvpolyPoly28
import Proofs.NumberField.NumberFieldPlaceFinrankEq17

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.M
open NumberField Height Module Filter Topology

section Lift
variable {K L : Type} [Field K] [Field L]

theorem eval₂_comp (s : K →+* L) (F : MvPolynomial (Fin 2) K) (w : Fin 2 → K) :
    MvPolynomial.eval₂ s (fun i => s (w i)) F = s (MvPolynomial.eval w F) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  rfl

theorem eval_eq_of_ring_hom_lem_2 (s : K →+* L) (F : MvPolynomial (Fin 2) K) (w : Fin 2 → K) :
    MvPolynomial.eval (fun i => s (w i)) (F.map s) = s (MvPolynomial.eval w F) := by
  rw [MvPolynomial.eval_map, eval₂_comp]

theorem eq_of_mvpoly_ring_hom_lem_33 {de : ℕ} (s : K →+* L) (f : AuxNs2124 K de) (g : AuxNs2124 L de) (c : L)
    (hF : g.F = MvPolynomial.C c * f.F.map s) (hG : g.G = MvPolynomial.C c * f.G.map s)
    (w : Fin 2 → K) : g.aux_sym_47 (fun i => s (w i)) = c • fun i => s (f.aux_sym_47 w i) := by
  funext i
  fin_cases i <;> simp [AuxNs2124.aux_sym_47, hF, hG, eval₂_comp]

theorem ne_zero_of_ring_hom_lem_2 (aux_sym_7333 : AuxNs604.AuxStruct23.aux_sym_67) {de : ℕ} (s : K →+* L) (f : AuxNs2124 K de)
    (g : AuxNs2124 L de) (hl : AuxNs604.AuxStruct23.AuxNs1031 s f g) (v : Fin 2 → K) :
    ∀ n : ℕ, ∃ c : L, c ≠ 0 ∧ g.aux_sym_47^[n] (fun i => s (v i)) = c • fun i => s (f.aux_sym_47^[n] v i)
  | 0 => ⟨1, one_ne_zero, by simp⟩
  | n + 1 => by
    obtain ⟨c, hc, h⟩ := ne_zero_of_ring_hom_lem_2 aux_sym_7333 s f g hl v n
    obtain ⟨a, ha, hF, hG⟩ := hl
    have hom := (aux_sym_7333 L de g).2.2.2.2.2.2.2.2
    refine ⟨c ^ de * a, mul_ne_zero (pow_ne_zero _ hc) ha, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, hom,
      eq_of_mvpoly_ring_hom_lem_33 s f g a hF hG, smul_smul]

theorem eq_of_matrix_ring_hom_lem_44 (s : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) (j : Fin 2) :
    mvpolyDef_183 (M.map s) j = (mvpolyDef_183 M j).map s := by
  simp [mvpolyDef_183, Matrix.map_apply]

theorem mvpoly_of_matrix_ring_hom_lem (s : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) (a : L)
    (F : MvPolynomial (Fin 2) K) :
    MvPolynomial.bind₁ (mvpolyDef_183 (M.map s)) (MvPolynomial.C a * F.map s) =
      MvPolynomial.C a * (MvPolynomial.bind₁ (mvpolyDef_183 M) F).map s := by
  have hA : mvpolyDef_183 (M.map s) = fun j => (mvpolyDef_183 M j).map s := funext (eq_of_matrix_ring_hom_lem_44 s M)
  rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.map_bind₁, hA]

theorem mvpoly_matrix_of_ring_hom_lem (s : K →+* L) (u : GL (Fin 2) K) (a : L) (F G : MvPolynomial (Fin 2) K)
    (i : Fin 2) :
    mvpolyMatrixDef_16 (Matrix.GeneralLinearGroup.map s u) (MvPolynomial.C a * F.map s)
        (MvPolynomial.C a * G.map s) i =
      MvPolynomial.C a * (mvpolyMatrixDef_16 u F G i).map s := by
  have hinv : (((Matrix.GeneralLinearGroup.map s u)⁻¹ : GL (Fin 2) L) :
      Matrix (Fin 2) (Fin 2) L) = ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).map s := by
    rw [← map_inv]
    rfl
  simp only [mvpolyMatrixDef_16, hinv]
  rw [mvpoly_of_matrix_ring_hom_lem, mvpoly_of_matrix_ring_hom_lem]
  simp only [map_add, map_mul, MvPolynomial.map_C, Matrix.GeneralLinearGroup.map_apply]
  ring

section NF
variable [NumberField K] [NumberField L]

theorem finrank_eq_of_mvpoly_ring_hom_lem_2 (s : K →+* L) (de : ℕ) (a : L) (ha : a ≠ 0)
    (P : Fin 2 → MvPolynomial (Fin 2) K) (Q : Fin 2 → MvPolynomial (Fin 2) L)
    (hQ : ∀ i, Q i = MvPolynomial.C a * (P i).map s) :
    (finrank ℚ K : ℝ) * mvpolyDef_161 de Q = finrank ℚ L * mvpolyDef_161 de P := by
  have hc : coeffDef_3 de Q = a • fun p => s (coeffDef_3 de P p) := by
    funext p
    simp [coeffDef_3, hQ, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  simp only [mvpolyDef_161]
  rw [hc, logHeight_smul_eq_logHeight _ ha]
  exact aux_lem_6705 K L _ s _

theorem finrank_eq_of_mvpoly_ring_hom_lem {de : ℕ} (s : K →+* L) (f : AuxNs2124 K de) (g : AuxNs2124 L de) (a : L) (ha : a ≠ 0)
    (hF : g.F = MvPolynomial.C a * f.F.map s) (hG : g.G = MvPolynomial.C a * f.G.map s) :
    (finrank ℚ K : ℝ) * AuxNs604.AuxStruct23.aux_decl_53 g = finrank ℚ L * AuxNs604.AuxStruct23.aux_decl_53 f := by
  have h := finrank_eq_of_mvpoly_ring_hom_lem_2 s de a ha ![f.F, f.G] ![g.F, g.G] (by
    intro i
    fin_cases i <;> simp [hF, hG])
  simp only [AuxNs604.AuxStruct23.aux_decl_53]
  rw [mul_add, mul_add, h]
  ring

theorem finrank_le_of_mvpoly_ring_hom_lem_2 {de : ℕ} (s : K →+* L) (f : AuxNs2124 K de) (g : AuxNs2124 L de) (a : L) (ha : a ≠ 0)
    (hF : g.F = MvPolynomial.C a * f.F.map s) (hG : g.G = MvPolynomial.C a * f.G.map s) :
    (finrank ℚ K : ℝ) * size g ≤ finrank ℚ L * size f := by
  have aux_sym_7216 : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have aux_sym_5214 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hu : ∀ u : GL (Fin 2) K, (finrank ℚ K : ℝ) *
      mvpolyDef_161 de (mvpolyMatrixDef_16 (Matrix.GeneralLinearGroup.map s u) g.F g.G) =
        finrank ℚ L * mvpolyDef_161 de (mvpolyMatrixDef_16 u f.F f.G) := by
    intro u
    refine finrank_eq_of_mvpoly_ring_hom_lem_2 s de a ha _ _ fun i => ?_
    rw [hF, hG, mvpoly_matrix_of_ring_hom_lem]
  have hbdd : BddBelow (Set.range fun u : GL (Fin 2) L => mvpolyDef_161 de (mvpolyMatrixDef_16 u g.F g.G)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact logHeight_nonneg _
  have hinf : (finrank ℚ K : ℝ) * (⨅ u : GL (Fin 2) L, mvpolyDef_161 de (mvpolyMatrixDef_16 u g.F g.G)) /
      finrank ℚ L ≤ ⨅ u : GL (Fin 2) K, mvpolyDef_161 de (mvpolyMatrixDef_16 u f.F f.G) := by
    refine le_ciInf fun u => ?_
    rw [div_le_iff₀ aux_sym_5214]
    calc (finrank ℚ K : ℝ) * (⨅ u : GL (Fin 2) L, mvpolyDef_161 de (mvpolyMatrixDef_16 u g.F g.G))
        ≤ finrank ℚ K * mvpolyDef_161 de (mvpolyMatrixDef_16 (Matrix.GeneralLinearGroup.map s u) g.F g.G) :=
          mul_le_mul_of_nonneg_left (ciInf_le hbdd _) aux_sym_7216.le
      _ = finrank ℚ L * mvpolyDef_161 de (mvpolyMatrixDef_16 u f.F f.G) := hu u
      _ = mvpolyDef_161 de (mvpolyMatrixDef_16 u f.F f.G) * finrank ℚ L := mul_comm _ _
  rw [div_le_iff₀ aux_sym_5214] at hinf
  simp only [size]
  rw [mul_add, mul_add]
  nlinarith [hinf]

theorem finrank_eq_of_ring_hom_lem (aux_sym_7333 : AuxNs604.AuxStruct23.aux_sym_67) (hM3 : AuxNs604.AuxStruct23.aux_sym_7414) {de : ℕ} (hde : 2 ≤ de) (s : K →+* L)
    (f : AuxNs2124 K de) (g : AuxNs2124 L de) (hl : AuxNs604.AuxStruct23.AuxNs1031 s f g) (v : Fin 2 → K)
    (aux_sym_10642 : v ≠ 0) :
    (finrank ℚ K : ℝ) * AuxNs604.AuxStruct23.aux_sym_6589 g (fun i => s (v i)) = finrank ℚ L * AuxNs604.AuxStruct23.aux_sym_6589 f v := by
  obtain ⟨C, -, hC⟩ := hM3 de hde
  have aux_sym_4750 : (fun i => s (v i)) ≠ 0 := by
    intro h
    apply aux_sym_10642
    funext i
    have hi := congrFun h i
    simp only [Pi.zero_apply] at hi
    exact s.injective (by rw [hi]; simp)
  have h_step_53533 := ((hC L g _ aux_sym_4750).1).const_mul (finrank ℚ K : ℝ)
  have aux_sym_10772 := ((hC K f v aux_sym_10642).1).const_mul (finrank ℚ L : ℝ)
  have hseq : (fun n : ℕ => (finrank ℚ K : ℝ) *
      (logHeight (g.aux_sym_47^[n] (fun i => s (v i))) / (de : ℝ) ^ n)) =
      fun n : ℕ => (finrank ℚ L : ℝ) * (logHeight (f.aux_sym_47^[n] v) / (de : ℝ) ^ n) := by
    funext n
    obtain ⟨c, hc, h⟩ := ne_zero_of_ring_hom_lem_2 aux_sym_7333 s f g hl v n
    rw [h, logHeight_smul_eq_logHeight _ hc, mul_div_assoc', mul_div_assoc',
      aux_lem_6705 K L (Fin 2) s _]
  rw [hseq] at h_step_53533
  exact tendsto_nhds_unique h_step_53533 aux_sym_10772

end NF

end Lift

theorem aux_lem_25702 (aux_sym_7333 : AuxNs604.AuxStruct23.aux_sym_67) (h_step_14215 : AuxNs604.AuxStruct23.aux_sym_1090) (hM3 : AuxNs604.AuxStruct23.aux_sym_7414) : AuxNs604.AuxStruct23.numberFieldFinrankRingHomDef_44 := by
  intro de hde K L _ _ _ _ s f g hl
  obtain ⟨a, ha, hF, hG⟩ := hl
  exact ⟨finrank_eq_of_mvpoly_ring_hom_lem s f g a ha hF hG, finrank_le_of_mvpoly_ring_hom_lem_2 s f g a ha hF hG, fun v aux_sym_10642 =>
    ⟨finrank_eq_of_ring_hom_lem aux_sym_7333 hM3 hde s f g ⟨a, ha, hF, hG⟩ v aux_sym_10642, ne_zero_of_ring_hom_lem_2 aux_sym_7333 s f g ⟨a, ha, hF, hG⟩ v⟩⟩

end AuxNs604.M
