import Proofs.Polynomial.PolyComplexNormEq

noncomputable section

open Complex
open scoped ComplexOrder

namespace aux_sym_7646.aux_sym_8701.aux_sym_6404

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V)

theorem complex_eq_lem_211 (w : E n) : G.aux_sym_1850 w = (1 / 2 : ℂ) • (G.i w + (-I) • G.i (I • w)) := by
  rw [AuxNs3443.aux_sym_1850, neg_smul, ← sub_eq_add_neg]

theorem aux_eq_lem_3568 (j : Fin n) (w : E n) : aux_sym_9322 j w = w j := rfl
theorem aux_eq_lem_3197 (ξ : E n →L[ℝ] ℂ) (w : E n) : aux_sym_4629 ξ w = starRingEnd ℂ (ξ w) := rfl
theorem aux_eq_lem_9440 (ξ : E n →L[ℝ] ℂ) : aux_sym_4629 (aux_sym_4629 ξ) = ξ := by
  apply ContinuousLinearMap.ext
  intro w
  rw [aux_eq_lem_3197, aux_eq_lem_3197, Complex.conj_conj]

theorem aux_eq_lem_15915 (j k : Fin n) : (Pi.single k 1 : E n) j = aux_decl_102 j k := by
  rw [Pi.single_apply, aux_decl_102]

theorem complex_eq_lem_391 (j k : Fin n) : starRingEnd ℂ (aux_decl_102 j k) = aux_decl_102 j k := by
  unfold aux_decl_102
  split_ifs <;> simp

theorem aux_sym_1814 [FiniteDimensional ℂ V] (hD : complexSumDef_33) : aux_sym_7490 G.a G.b G.a' G.b' := by
  have h := (hD n V G).1
  have hI : I * I = -1 := I_mul_I
  refine ⟨fun j k => G.aux_sym_2758 _ _, fun j k => G.aux_sym_2758 _ _, fun j k => G.aux_sym_2758 _ _, fun j k => ?_, fun j k => ?_, fun j k => ?_,
    fun j k => ?_, fun j k => ?_, fun j k => ?_, fun j k => ?_⟩
  · rw [AuxNs3443.a', AuxNs3443.a', complex_eq_lem_211, complex_eq_lem_211]
    exact eq_zero_of_complex_lem_145 (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · rw [AuxNs3443.a', AuxNs3443.b', complex_eq_lem_211, AuxNs3443.aux_sym_795]
    exact eq_zero_of_complex_lem_145 (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · rw [AuxNs3443.b', AuxNs3443.b', AuxNs3443.aux_sym_795, AuxNs3443.aux_sym_795]
    exact eq_zero_of_complex_lem_145 (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · refine (h (aux_sym_9322 j) (Pi.single k 1)).1.trans ?_
    congr 1
    rw [aux_eq_lem_3568, aux_eq_lem_3568, Pi.smul_apply, aux_eq_lem_15915, smul_eq_mul]
    linear_combination (-(1 / 2 : ℂ) * aux_decl_102 j k) * hI
  · refine (h (aux_sym_9322 j) (Pi.single k 1)).2.1.trans ?_
    rw [← zero_smul ℂ (1 : V →L[ℂ] V)]
    congr 1
    rw [aux_eq_lem_3568, aux_eq_lem_3568, Pi.smul_apply, aux_eq_lem_15915, smul_eq_mul]
    linear_combination ((1 / 2 : ℂ) * aux_decl_102 j k) * hI
  · refine (h (aux_sym_4629 (aux_sym_9322 j)) (Pi.single k 1)).1.trans ?_
    rw [← zero_smul ℂ (1 : V →L[ℂ] V)]
    congr 1
    rw [aux_eq_lem_3197, aux_eq_lem_3197, aux_eq_lem_3568, aux_eq_lem_3568, Pi.smul_apply, aux_eq_lem_15915, smul_eq_mul, map_mul, complex_eq_lem_391, conj_I]
    linear_combination ((1 / 2 : ℂ) * aux_decl_102 j k) * hI
  · refine (h (aux_sym_4629 (aux_sym_9322 j)) (Pi.single k 1)).2.1.trans ?_
    congr 1
    rw [aux_eq_lem_3197, aux_eq_lem_3197, aux_eq_lem_3568, aux_eq_lem_3568, Pi.smul_apply, aux_eq_lem_15915, smul_eq_mul, map_mul, complex_eq_lem_391, conj_I]
    linear_combination (-(1 / 2 : ℂ) * aux_decl_102 j k) * hI

theorem sum_eq_lem_129 : G.L 1 = I • ∑ j, G.a j * G.b j := by
  simp [AuxNs3443.L, Matrix.one_apply]

theorem sum_eq_lem_406 : G.Λ 1 = (-I) • ∑ j, G.b' j * G.a' j := by
  simp [AuxNs3443.Λ, Matrix.one_apply]

theorem sum_eq_lem (h : aux_sym_7490 G.a G.b G.a' G.b') : G.T 1 = ∑ k, aux_decl_268 G.a G.b G.a' G.b' k := by
  rw [AuxNs3443.T, sum_eq_lem_129, sum_eq_lem_406, smul_sub, smul_smul, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, neg_smul, one_smul,
    AuxNs3443.N, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := h.aux_sym_6002 k k
  rw [aux_decl_102, if_pos rfl, one_smul] at e
  unfold aux_decl_268
  linear_combination (norm := noncomm_ring) - e

theorem of_complex_lem_751 {X Y : V →L[ℂ] V} (h : G.complexDef_106 X Y) : G.complexDef_106 Y X := fun u v => by
  rw [← G.complex_fld_2, ← h, G.complex_fld_2]

theorem eq_of_complex_lem_250 [FiniteDimensional ℂ V] (hP : algHomComplexListDef) (hD : complexSumDef_33) (j : Fin n) : G.σ 1 * G.a j = G.b' j * G.σ 1 ∧
    G.σ 1 * G.b' j = G.a j * G.σ 1 ∧ G.σ 1 * G.a' j = G.b j * G.σ 1 ∧ G.σ 1 * G.b j = G.a' j * G.σ 1 :=
  (aux_sym_1814 G hD).aux_sym_6061 hP j _ (by rw [AuxNs3443.σ, sum_eq_lem G (aux_sym_1814 G hD)])

theorem eq_of_complex_lem_169 [FiniteDimensional ℂ V] (hP : algHomComplexListDef) (hD : complexSumDef_33) (j : Fin n) (u v : V) :
    G.q (G.a j u) (G.σ 1 v) = G.q u (G.σ 1 (G.a' j v)) ∧ G.q (G.a' j u) (G.σ 1 v) = G.q u (G.σ 1 (G.a j v)) ∧
    G.q (G.b j u) (G.σ 1 v) = G.q u (G.σ 1 (G.b' j v)) ∧ G.q (G.b' j u) (G.σ 1 v) = G.q u (G.σ 1 (G.b j v)) := by
  obtain ⟨s1, s2, aux_sym_7098, aux_sym_9858⟩ := eq_of_complex_lem_250 G hP hD j
  have aux_sym_1323 : G.complexDef_106 (G.a j) (G.b j) := fun u v => G.aux_sym_8398 _ u v
  have aux_sym_1492 : G.complexDef_106 (G.a' j) (G.b' j) := ((hD n V G).1 0 (Pi.single j 1)).2.2.1
  refine ⟨(aux_sym_1323 _ _).trans ?_, (aux_sym_1492 _ _).trans ?_, (of_complex_lem_751 G aux_sym_1323 _ _).trans ?_, (of_complex_lem_751 G aux_sym_1492 _ _).trans ?_⟩
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) aux_sym_7098.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) s1.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) s2.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) aux_sym_9858.symm

theorem eq_of_complex_lem_652 [FiniteDimensional ℂ V] (hP : algHomComplexListDef) (hL : detComplexDef_5) {g : aux_sym_5046 n} (hg : g.PosDef) : G.σ g G.top = G.top := by
  have h := (hL n V G g hg).2.2.2.2.2.2.1
  have := ((hP (V →L[ℂ] V) n (G.T g)).2.2.2 V
    (AlgHom.ofLinearMap (ContinuousLinearMap.coeLM ℂ) rfl fun _ _ => rfl) 0 G.top (Nat.zero_le n)
      (h.trans (by simp [aux_sym_118]))).2
  rw [pow_zero, one_smul] at this
  exact this

theorem aux_sym_2601 [FiniteDimensional ℂ V] (hP : algHomComplexListDef) (hD : complexSumDef_33) (hL : detComplexDef_5) (u : V) (hu : u ≠ 0) :
    0 < (G.q u (G.σ 1 u)).re := by
  have c := aux_sym_1814 G hD
  have ad := eq_of_complex_lem_169 G hP hD
  refine lt_of_complex_norm_lem_4 (Sum.elim G.a G.b') (Sum.elim G.a' G.b) (fun u => G.q u ∘L G.σ 1) ?_ ?_ ?_ ?_ ?_ ?_ u hu
  · rintro (i | i) (k | k)
    · exact c.aux_sym_1895 i k
    · exact c.aux_sym_2863 i k
    · exact (add_comm _ _).trans (c.aux_sym_2863 k i)
    · exact c.fld_1770 i k
  · rintro (i | i)
    · exact (c.aa' i i).trans (by rw [aux_decl_102, if_pos rfl, one_smul])
    · exact ((add_comm _ _).trans (c.aux_sym_6002 i i)).trans (by rw [aux_decl_102, if_pos rfl, one_smul])
  · rintro (i | i) (k | k) hik
    · exact (c.aa' i k).trans (by rw [aux_decl_102, if_neg fun e => hik (congrArg _ e), zero_smul])
    · exact c.aux_sym_1303 i k
    · exact (add_comm _ _).trans (c.fld_2368 k i)
    · exact ((add_comm _ _).trans (c.aux_sym_6002 k i)).trans (by rw [aux_decl_102, if_neg fun e => hik (congrArg _ e.symm), zero_smul])
  · rintro (i | i) u v
    · exact (ad i u v).1
    · exact (ad i u v).2.2.2
  · rintro (i | i) u v
    · exact (ad i u v).2.1
    · exact (ad i u v).2.2.1
  · intro u hu h
    obtain ⟨s, rfl⟩ := (hD n V G).2.2.2.2.2.2.2.2.2.2.2.1 u fun j => ⟨h (.inl j), h (.inr j)⟩
    have hs : s ≠ 0 := fun e => hu (by rw [e, zero_smul])
    have aux_sym_626 : G.q G.top G.top = 1 := G.aux_sym_2998
    show 0 < (G.q (s • G.top) (G.σ 1 (s • G.top))).re
    rw [map_smul (G.σ 1), eq_of_complex_lem_652 G hP hL Matrix.PosDef.one, map_smul (G.q (s • G.top)), map_smulₛₗ G.q, ContinuousLinearMap.smul_apply, aux_sym_626,
      smul_eq_mul, smul_eq_mul, mul_one, Complex.mul_conj, ofReal_re]
    exact normSq_pos.2 hs

end aux_sym_7646.aux_sym_8701.aux_sym_6404

namespace aux_sym_7646.aux_sym_8701
open aux_sym_6404

theorem aux_lem_18448 : algHomComplexListDef → detComplexNormDef → detNormDef → complexSumDef_33 → detComplexDef_5 → auxDef_11205 := by
  intro hP h_step_8352 hΓ hD hL n V _ _ _ G g hg
  obtain ⟨sl, c1, c2, -, aux_sym_5937, h_step_44422, -, -⟩ := hL n V G g hg
  obtain ⟨-, -, A, A', aux_sym_966, -, aux_sym_7635, aux_sym_4725, dA, eg⟩ := (h_step_8352 n).2.1 g hg
  obtain ⟨h_step_37974, h_step_44019, -, -, h_step_52081, -⟩ := hΓ n V G
  obtain ⟨-, -, -, aux_sym_9054, aux_sym_2971, -, -, h_step_15625, -⟩ := hD n V G
  obtain ⟨-, -, aux_sym_7517, h_step_44973, h_step_10489⟩ := (hL n V G 1 Matrix.PosDef.one).2.2.2.2.2.2.2 A aux_sym_966 dA.ne'
  rw [← eg] at aux_sym_7517 h_step_44973 h_step_10489
  have inv : G.Γ A * G.Γ A' = 1 := by rw [← h_step_44019, aux_sym_4725, h_step_37974]
  have nN : G.Γ A * G.N = G.N * G.Γ A := by
    have : aux_sym_5531 n ∘L A = A ∘L aux_sym_5531 n := ContinuousLinearMap.ext fun y => (aux_sym_966 y).symm
    rw [aux_sym_2971, mul_smul_comm, smul_mul_assoc, (aux_sym_9054 A _ _ this).1]
  have aux_sym_10039 : G.T g * G.Γ A = G.Γ A * G.T 1 := by
    simp only [AuxNs3443.T, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, nN, aux_sym_7517, h_step_44973]
  have g1 : finsetAevalDef_2 n (G.T 1) := by
    rw [sum_eq_lem G (aux_sym_1814 G hD)]
    exact (aux_sym_1814 G hD).aux_sym_8744
  have aux_sym_8744 : finsetAevalDef_2 n (G.T g) := by
    unfold finsetAevalDef_2 at g1 ⊢
    have := aeval_eq_of_poly_complex_lem_3 aux_sym_10039 (Lagrange.nodal (Finset.range (n + 1)) (aux_sym_118 n))
    rw [g1, mul_zero] at this
    rw [← mul_one (Polynomial.aeval (G.T g) _), ← inv, ← mul_assoc, this, zero_mul]
  refine ⟨aux_sym_8744, ?_, fun u hu => ?_, aux_eq_lem_6014 hP sl c1 c2 aux_sym_8744, ?_⟩
  · refine ((hP _ n (G.T g)).2.1 G.complexDef_106 (G.T g) (fun u v => rfl) (fun u v => ?_) (fun x x' y y' hx hy => ⟨fun u v => ?_, fun u v => ?_⟩)
      fun c x x' hx u v => ?_).2
    · have e1 := h_step_15625 u v
      have e2 : G.q (G.L g u) v = -G.q u (G.L g v) := (aux_sym_5937 u v).trans (map_neg (G.q u) (G.L g v))
      have aux_sym_7858 : G.q (G.Λ g u) v = -G.q u (G.Λ g v) := (h_step_44422 u v).trans (map_neg (G.q u) (G.Λ g v))
      show G.q (G.N u + I • (G.L g u - G.Λ g u)) v = G.q u (G.N v + I • (G.L g v - G.Λ g v))
      rw [map_add G.q, map_smulₛₗ G.q, map_sub G.q, map_add (G.q u), map_smul (G.q u), map_sub (G.q u), conj_I,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, e1, e2, aux_sym_7858,
        smul_eq_mul, smul_eq_mul]
      ring
    · show G.q (x u + y u) v = G.q u (x' v + y' v)
      rw [map_add G.q, map_add (G.q u), ContinuousLinearMap.add_apply, hx, hy]
    · exact (hx (y u) v).trans (hy u (x' v))
    · show G.q ((c : ℂ) • x u) v = G.q u ((c : ℂ) • x' v)
      rw [map_smulₛₗ G.q, map_smul (G.q u), ContinuousLinearMap.smul_apply, conj_ofReal, hx]
  · have aux_sym_538 : G.Γ A (G.Γ A' u) = u := congrArg (fun f : V →L[ℂ] V => f u) inv
    have hu' : G.Γ A' u ≠ 0 := fun e => hu (by rw [← aux_sym_538, e, map_zero])
    have aux_sym_4847 : G.Γ A (G.σ 1 (G.Γ A' u)) = G.σ g (G.Γ A (G.Γ A' u)) := congrArg (fun f : V →L[ℂ] V => f (G.Γ A' u)) h_step_10489
    have := h_step_52081 A (G.Γ A' u) (G.σ 1 (G.Γ A' u))
    rw [aux_sym_4847, aux_sym_538] at this
    rw [this, re_ofReal_mul]
    exact mul_pos dA (aux_sym_2601 G hP hD hL _ hu')
  · have : G.T g * G.N = G.N * G.T g := ((Commute.refl G.N).add_right ((c1.sub_right c2).smul_right I)).symm.eq
    exact ((hP _ n (G.T g)).1 _ _ this).2.symm

end aux_sym_7646.aux_sym_8701
