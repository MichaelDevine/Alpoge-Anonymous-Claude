import Proofs.NumberField.NumberFieldMatrixFinrankDefs
import Proofs.Matrix.MatrixDetTraceLe6
import Proofs.Matrix.MatrixTraceFinrankEq
import Proofs.IntermediateField.IntermediateFieldMatrixLinearMapMem
import Proofs.Matrix.MatrixDetTraceNeZero2
set_option autoImplicit false

open aux_sym_9716 in
theorem aux_sym_3085.P.AuxNs6636.aux_lem_19481 (aux_sym_7266 : auxDef_12990) (aux_sym_1716 : auxDef_2683) (aux_sym_3763 : auxDef_3040) (num : aux_sym_9716.AuxNs1720) {h R : ℕ} {k : aux_sym_9078.aux_sym_7320.AuxStruct297} {W : aux_sym_9078.aux_sym_3628 h}
    (sc : Sc h R) (fd : FiniteDimensional ℚ k) (aux_sym_7136 : aux_sym_9716.Over k W) : ∃ N ≤ aux_sym_9716.aux_sym_9569 99 R (Module.finrank ℚ k),
      aux_sym_9716.Proj (aux_sym_9716.Hom (.matrixDef_266 (-aux_sym_9078.aux_sym_822 W)) (.matrixDef_266 (-aux_sym_9078.aux_sym_822 W)) ⊥) N := by
  obtain ⟨γ, 𝔥, red, adm, aux_sym_10448⟩ := aux_sym_7266 h R k W sc fd aux_sym_7136
  obtain ⟨aux_sym_7269, sc⟩ := sc
  obtain ⟨-, -, hR⟩ := sc h le_rfl
  have o : aux_sym_364 ℝ (1 : aux_sym_9078.AuxNs196 h ℤ) * -aux_sym_9078.aux_sym_822 W = -aux_sym_9078.aux_sym_822 W * aux_sym_364 ℝ (1 : aux_sym_9078.AuxNs196 h ℤ) := by
    rw [aux_sym_9716.P.AuxNs61.aux_eq_lem_14325, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨N, hN, pr, -⟩ := (aux_sym_3763 (aux_sym_9078.aux_sym_6975 h) h R _ _ (-aux_sym_9078.aux_sym_822 W) aux_sym_7269 hR
    ((aux_sym_3763 (aux_sym_9078.aux_sym_6975 h) h R 0 W _ aux_sym_7269 hR ⟨1, 1, Matrix.mul_one 1, o, o⟩ aux_sym_7136.1).1 γ) red.1).2 ⟨red, aux_sym_1716 h R _ _ 𝔥 aux_sym_7269 hR adm aux_sym_10448⟩
  exact ⟨N, hN.trans (num.1 4 17 99 R _ _ aux_sym_7269 (by omega) (by omega) (num.1 9 16 17 R _ _ aux_sym_7269 (by omega) (by omega) le_rfl)), pr⟩

open aux_sym_3085.P.AuxNs3942 aux_sym_3085.P.AuxNs6636 Matrix Module in
theorem aux_sym_3085.P.aux_sym_7045 (aux_sym_3592 : aux_sym_3085.algHomDef_233) (aux_sym_7266 : aux_sym_9716.auxDef_12990) (aux_sym_1716 : aux_sym_9716.auxDef_2683) (aux_sym_3763 : aux_sym_9716.auxDef_3040) (adj : aux_sym_9716.auxDef_3765) (nm : aux_sym_9716.AuxNs1720) : aux_sym_3085.auxDef_13510 := by
  intro h e W c ε θ aux_sym_5355 k fd lv U hU
  have s : W ∈ aux_sym_9078.aux_sym_5808 h := aux_sym_5355.sg
  have d0 : 0 < finrank ℚ k := finrank_pos
  obtain ⟨N, hN, pr⟩ : ∃ N ≤ (2 * finrank ℚ k) ^ ack 7 h, aux_sym_9716.Proj (aux_sym_9716.Hom (.matrixDef_266 (-aux_sym_9078.aux_sym_822 W)) (.matrixDef_266 (-aux_sym_9078.aux_sym_822 W)) ⊥) N := by
    rcases h with _ | n
    · exact ⟨1, Nat.one_le_pow _ _ (by omega), one_pos, fun x => ⟨0, zero_mem _, fun w _ => Fintype.sum_empty _⟩⟩
    obtain ⟨R, sc, hb⟩ := nm.2.2 n
    have q := (k.equivMap e.toRatAlgHom).toLinearEquiv
    have le : n + 1 ≤ 32 * (n + 1) ^ 2 := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))
    obtain ⟨N, hN, pr⟩ := aux_lem_19481 aux_sym_7266 aux_sym_1716 aux_sym_3763 nm (R := R) ⟨sc.1, fun h' l => sc.2 h' (l.trans le)⟩ q.finiteDimensional
      (aux_sym_7916 aux_sym_5355 k fun s N n0 => (lv s N n0).imp fun U u =>
        ⟨u.1, fun a ha => (aux_sym_3592 _ e W c ε θ aux_sym_5355 k lv).2 s N U a n0 u.1 u.2.1 ha⟩)
    rw [← q.finrank_eq] at hN
    exact ⟨N, hN.trans ((hb _ d0).trans (aux_sym_373 5 n _ (Nat.le_add_right 3 2) d0)), pr⟩
  generalize (2 * finrank ℚ k) ^ ack 7 h = X at hN ⊢
  obtain ⟨om, ho⟩ : ∃ om : (aux_sym_9078.aux_sym_6975 h → ℝ) →ₗ[ℝ] (Fin h → ℂ), ∀ v, om v = aux_sym_9078.aux_sym_9036 W *ᵥ fun i => (v i : ℂ) :=
    ⟨(aux_sym_9078.aux_sym_9036 W).mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealCLM.toLinearMap.compLeft _, fun _ => rfl⟩
  have inj : Function.Injective om := fun a b q => complex_injective_lem s ((ho a).symm.trans (q.trans (ho b)))
  have aux_sym_1850 := aux_sym_9716.P.AuxStruct228.aux_lem_31040 s
  obtain ⟨y, aux_sym_10865, H⟩ := aux_sym_9851 (aux_sym_9716.P.AuxNs61.subgroup_iff_of_matrix_lem (.matrixDef_266 (-aux_sym_9078.aux_sym_822 W))) aux_sym_1850.2.1.1 aux_sym_1850.2.1.2 pr.2 (adj Unit _ _ 1 _ ⊥ aux_sym_1850).2 om
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_pi_fintype, mul_two])).1 inj⟩
    (fun v => by
      rw [ho, ho, aux_sym_3085.P.AuxNs3942.aux_decl_221, mulVec_mulVec, ← smul_mulVec]
      exact congrArg (· *ᵥ _) (aux_sym_9716.P.AuxNs3812.aux_eq_lem_14745 s)) U (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := aux_sym_2950.T.aux_sym_4814.aux_sym_9014.1 ha
      refine ⟨Sum.elim l.2 (-l.1), ((ho _).trans (complex_eq_lem_519 W _).symm).trans (congrArg _ ?_)⟩
      ext <;> simp [aux_decl_24, AuxNs2092.K.aux_sym_5846]) hU
  have hb := (aux_sym_9716.P.AuxNs61.subgroup_iff_of_matrix_lem _ _).1 aux_sym_10865
  obtain ⟨M, hM⟩ := aux_decl_946 (aux_sym_9716.P.AuxNs3812.aux_eq_lem_14745 s) (complex_injective_lem s) matrix_complex_eq_lem_17 hb
  have pd := ((aux_sym_9078.aux_lem_18853 _).1 W s).2.2.1
  have aux_sym_10448 := aux_sym_8430 s hb hM fun x => (aux_sym_1413 pd (aux_eq_lem_9948 s hb) x).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
    (by simpa using pd.posSemidef.dotProduct_mulVec_nonneg x))
  exact ⟨N, _, aux_decl_389 y, M, pr.1, hN, ⟨M, aux_sym_10448⟩, aux_mem_lem_2737 y, aux_sym_10448.1, H (M *ᵥ ·) fun v => by rw [ho, ho]; exact hM v⟩
