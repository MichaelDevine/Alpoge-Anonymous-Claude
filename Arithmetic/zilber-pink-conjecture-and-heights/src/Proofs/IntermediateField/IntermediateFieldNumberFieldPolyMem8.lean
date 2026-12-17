import Proofs.NumberField.NumberFieldPadicPolyMem2
import Proofs.Matrix.MatrixDetTrace56
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyNeZero3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs4961
open aux_sym_6671 Matrix Module NumberField L aux_sym_3065 aux_sym_2639.R
open aux_sym_2639 (AuxNs369)
open scoped IntermediateField
variable {D : AuxStruct54} {ε : aux_sym_5046 D.n ℂ} {R : ℕ} {z : ℂ}
theorem aux_sym_1771 (a : aux_sym_3583 D.n ℂ) : a ∈ aux_sym_13 ⊤ := aux_lem_3956.2 fun _ => trivial
theorem aux_lem_25357 (D : AuxStruct54) : aux_sym_5784 D.L (aux_sym_13 ⊤) := ⟨fun _ _ _ _ => aux_sym_1771 _, fun x h a _ => by
  rw [aux_decl_12, trace_eq_lem_82, (ext_iff_mulVec.2 fun b => by rw [aux_eq_lem_10312, zero_mulVec]; exact neg_eq_zero.2 (h b (aux_sym_1771 b)) : aux_sym_6671.ad D.L ℂ x = 0), zero_mul,
    trace_zero], (aux_lem_3347 (aux_sym_122.aux_lem_18342 (mem_connectedComponentIn D.mem)) bot_le).inv.imp fun _ h => ⟨h.1, fun _ _ => aux_sym_1771 _, h.2.2⟩⟩
theorem aux_lem_23821 (h : AuxNs369 D ε) : aux_sym_6941 D.L (aux_sym_13 ⊤) ε := by
  have i : ∀ a b, ε *ᵥ b = b → ε *ᵥ aux_sym_1028 D.L a b = aux_sym_1028 D.L a b := fun a b u => by rw [aux_sym_1028, mulVec_mulVec, h.2.1, ← mulVec_mulVec, u]
  refine ⟨h.1, complex_iff_lem_41.1 (aux_sym_6929.AuxNs1318.aux_eq_lem_3972 h.2.1), fun z => h.2.2.prop.1 (by rw [z]; simp), fun _ => aux_sym_1771 _, fun a _ => i a, fun W w x m u z b =>
    (h.2.2.le_of_le (y := W ⊓ LinearMap.range ε.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨x, ⟨m, x, u⟩, z⟩, eq_top_iff.2 fun a _ =>
      B.aux_iff_lem_794.2 ?_⟩ inf_le_right ⟨b, rfl⟩).1⟩
  rintro _ ⟨v, c, rfl⟩
  have : ε *ᵥ ε *ᵥ c = ε *ᵥ c := by rw [mulVec_mulVec, h.1]
  exact ⟨w a (aux_sym_1771 a) _ v this, _, i a _ this⟩
theorem card_le_of_complex_finset_lem_3 {s : Finset (aux_sym_5046 D.n ℂ)} (h : ∀ ε, ε ∈ s ↔ AuxNs369 D ε) : s.card ≤ D.n :=
  let ⟨_, a, b, _⟩ := (aux_lem_25357 D).aux_decl_456
  (Finset.card_le_card fun ε m => (b ε).2 (aux_lem_23821 ((h ε).1 m))).trans a
theorem det_lem_12 (h : AuxNs369 D ε) : aux_sym_6929.AuxNs5577 (aux_sym_9261 D.L ℤ).det.natAbs ε := by
  simpa using aux_sym_6929.AuxNs5395.of_matrix_det_lem_13 (q := 1) (q' := 1) (N := 1) (aux_sym_6929.AuxNs5395.aux_lem_4615 (aux_sym_6929.AuxNs5395.aux_lem_5333 (aux_lem_23821 h) (aux_lem_25357 D))) (aux_lem_23821 h) (aux_lem_25357 D)
    ⟨one_pos, fun a => ⟨a, trivial, fun x _ => by simp⟩⟩ (fun a b => by
      rw [trace_eq_lem_82, mul_assoc (aux_sym_6671.ad _ _ _), aux_sym_6929.AuxNs1318.aux_eq_lem_4900 h.2.1 b, mul_assoc ε, ← h.2.1, ← mul_assoc ε, h.1]) (one_mul _).dvd
theorem det_lt_lem_2 (D : AuxStruct54) : 0 < (aux_sym_9261 D.L ℤ).det.natAbs :=
  Int.natAbs_pos.2 fun z => det_ne_zero_lem_7 (R := ℚ) D.mem ((Int.cast_det (aux_sym_9261 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
theorem det_le_lem_21 (h : ∀ i j k, (D.L.c i j k).natAbs ≤ R) :
    (aux_sym_9261 D.L ℤ).det.natAbs ≤ D.n.factorial * (D.n * (D.n * (R * R))) ^ D.n := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  have := det_le (A := aux_sym_9261 D.L ℤ) (abv := AbsoluteValue.abs) fun i j => s _ _ fun a => s _ (R * R) fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))
  rw [AbsoluteValue.abs_apply, ← Int.natCast_natAbs, Fintype.card_fin, nsmul_eq_mul] at this
  exact_mod_cast this
variable (h : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0)
include h
theorem aux_ne_zero_lem_908 : ∃ m : ℤ, ∃ c ≤ R * (R + 1), m ≠ 0 ∧ W.aux_sym_1830 c (m * z) := by
  obtain ⟨P, p0, -, pc, aux_sym_874⟩ := h
  have b : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ R + 1 := fun σ => by
    have := Polynomial.IsRoot.norm_lt_cauchyBound (a := σ z) ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℂ) Int.cast_injective).2 p0)
      ((Polynomial.eval_map_algebraMap P _).trans ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom z P).trans (by rw [aux_sym_874, map_zero])))
    exact_mod_cast this.le.trans (add_le_add_left (b := _) (c := (R : NNReal)) ((div_le_self zero_le (by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, ← NNReal.coe_le_coe]
      simpa [Int.norm_eq_abs] using Int.cast_le (R := ℝ).2 (Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.2 p0)))).trans (Finset.sup_le fun i _ => by
        rw [Polynomial.coeff_map, ← NNReal.coe_le_coe]
        simpa [Int.norm_eq_abs] using Int.cast_le (R := ℝ).2 (pc i))) 1)
  refine ⟨P.leadingCoeff, _, le_rfl, Polynomial.leadingCoeff_ne_zero.2 p0, zsmul_eq_mul z _ ▸ isIntegral_leadingCoeff_smul P z aux_sym_874, fun σ => ?_⟩
  rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
  refine (mul_le_mul (b := (R : ℝ)) (by exact_mod_cast pc _) (b σ) (norm_nonneg _) (by positivity)).trans (le_trans ?_ (Real.add_one_le_exp _))
  push_cast
  linarith
theorem finrank_log_le_lem_8 (h_step_21356 : numberFieldFinrankDef_77) : IsAlgebraic ℚ z ∧ finrank ℚ ℚ⟮z⟯ ≤ R ∧
    ∃ r : ℕ, 0 < r ∧ AuxNs4222 r (aux_sym_3065.aux_sym_2949 ℚ⟮z⟯) ∧ Real.log r ≤ (2 * (R * (R * (R * (R + 1)) + R)) : ℕ) := by
  obtain ⟨m, c, cl, m0, hm⟩ := aux_ne_zero_lem_908 h
  obtain ⟨P, p0, pd, -, aux_sym_874⟩ := h
  have q0 := (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ) Int.cast_injective).2 p0
  have aux_sym_6386 := (Polynomial.aeval_map_algebraMap ℚ z P).trans aux_sym_874
  have a : IsAlgebraic ℚ z := ⟨_, q0, aux_sym_6386⟩
  have f := (IntermediateField.adjoin.finrank a.isIntegral).trans_le ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z aux_sym_6386) q0).trans
    (Polynomial.natDegree_map_le.trans pd))
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  have := IntermediateField.adjoin.finiteDimensional (K := ℚ) hm.1.tower_top
  have := B.aux_sym_1319 ℚ⟮m * z⟯
  have f' : (finrank ℚ ℚ⟮m * z⟯ : ℝ) ≤ R := by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem (intCast_mem _ m) (IntermediateField.mem_adjoin_simple_self ℚ z)))).trans f
  refine ⟨a, f, _, Int.natAbs_pos.2 (discr_ne_zero ℚ⟮m * z⟯), fun q O σ p n v i => B.aux_le_lem_4969 (IntermediateField.adjoin_simple_le_iff.2 ?_)
    ((h_step_21356 _).2 q O σ p n v i), ?_⟩
  · simpa [m0] using mul_mem (inv_mem (intCast_mem ℚ⟮m * z⟯ m)) (IntermediateField.mem_adjoin_simple_self ℚ (m * z))
  rw [Nat.cast_natAbs, Int.cast_abs]
  refine (E.AuxNs712.finrank_le_of_submodule_lem_2 (E.AuxNs712.submodule_lem (G := {m * z}) c.cast_nonneg fun x u => Set.mem_singleton_iff.1 u ▸ hm)).trans ?_
  have : (c : ℝ) ≤ R * (R + 1) := by exact_mod_cast cl
  push_cast
  gcongr
end aux_sym_4729.AuxNs4961
