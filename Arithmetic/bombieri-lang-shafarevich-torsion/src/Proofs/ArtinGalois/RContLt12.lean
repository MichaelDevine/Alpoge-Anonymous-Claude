import Proofs.ComplexAnalytic.RComplexAnalyticExists
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.R
open Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36 IsAbsExistsPred380)
open MatrixLinearNs2372.CurveReduction (IC polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs1650 MatrixLinearNs1270)
variable {g M m n : ℕ}

theorem cont_lt_lem_12 (j : Bool) (v : complexAnalyticDef_90 (g + g)) : AnalyticAt ℂ (complexAnalyticDef_116 j) v := by
  refine analyticAt_pi_iff.2 fun p => ?_
  simp only [complexAnalyticDef_116, mvpolyPolySuppDef_10, sym, submatrix_apply, of_apply]
  split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) _).analyticAt v
theorem artin_galois_eq_of_analytic_lem (H : IsCoreArithmeticLtPred76) (abs_eq_lem_212 : IsAnalyticEqPred) (hM : 0 < M) (h4 : 4 ∣ M) {r : ℝ} {y : Fin n → ℂ} {β : ℂ → complexAnalyticDef_90 g} {c₀ : MatrixLinearNs1568 g M}
    (hβ : AnalyticOnNhd ℂ β MatrixLinearNs4) (h : ∀ u ∈ MatrixLinearNs4, sym (β u) ∈ absDef_314 g ∧ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym (β u)) c₀ ≠ 0 ∧
      ∀ c, artin_galois_eq_lem_56 M c₀ (sym (β u)) c ∈ mvpolyPolyDef_588 (convex_measure_eq_lem_4730 r y u)) {l : ℕ} (hl : 0 < l) (a : ArtinGaloisFramesNs g) :
    IsMvpolyPolyAnalyticExistsPred4 r y fun u => subsetEqualIndicator l c₀ (sym (β u)) a := by
  refine polynomial_rings_eq_of_lin_indep_lem.2 ⟨fun u hu => ((abs_eq_lem_212 g _ _ (h u hu).1).comp (hβ u hu)).div ((abs_eq_lem_212 g _ _ (h u hu).1).comp (hβ u hu))
    (h u hu).2.1, fun u hu => ?_⟩
  have h1 := (complex_analytic_mem_lem_80 hM h4 (by omega) (artin_galois_prop_lem_422 H hl c₀ (h u hu).1) _ fun b c hc => by
    rw [complex_analytic_eq_lem_556 hM hl hc]; exact (h u hu).2.2 c).2 a
  have h2 := mul_mem (CurveReduction.mvpoly_poly_mem_lem_24 (convex_measure_eq_lem_4730 r y u) ((2 : ℚ) ^ g)⁻¹) h1
  push_cast at h2
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at h2
theorem artin_galois_mem_lem_392 (H : IsCoreArithmeticLtPred76) (abs_eq_lem_212 : IsAnalyticEqPred) : IsPolynomialRingsLtPred112 := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, h4, -⟩, -⟩, -⟩ L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ r y β - hξ C B
  have h1 : ∀ u ∈ MatrixLinearNs4, ∀ i, (β u).2 i ∈ mvpolyPolyDef_588 (convex_measure_eq_lem_4730 r y u) := fun u hu i => by
    obtain ⟨-, φ, a, b⟩ := C.matrix_linear_nonempty_lem_12 _ (B.2 u hu)
    have a' : convex_measure_eq_lem_4730 r y u = _ := a
    rw [a', show (β u).2 i = _ from b i]
    exact CurveReduction.artin_galois_mem_lem_256.2 fun O h h' => CurveReduction.artin_galois_mem_lem_256.1 (complex_analytic_mem_lem_82 φ (hξ i)) O (fun k => by simpa only [mvpoly_poly_le_lem_312] using h (finSuccEquiv n k)) h'
  have h2 : ∀ j, AnalyticOnNhd ℂ (fun u => complexAnalyticDef_116 j (β u).1) MatrixLinearNs4 := fun j u hu =>
    (cont_lt_lem_12 j _).comp (analyticAt_fst.comp (B.1 u hu))
  refine ⟨fun i => polynomial_rings_eq_of_lin_indep_lem.2 ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => h1 u hu i⟩,
    fun l hl a => ⟨artin_galois_eq_of_analytic_lem H abs_eq_lem_212 hM h4 (h2 false) (fun u hu => ?_) hl a, artin_galois_eq_of_analytic_lem H abs_eq_lem_212 hM h4 (h2 true) (fun u hu => ?_) hl a⟩⟩
  · obtain ⟨a1, -, a2, -, -, a3⟩ := (C.matrix_linear_nonempty_lem_12 _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).1 ▸ h1 u hu _⟩
  · obtain ⟨-, a1, -, a2, -, a3⟩ := (C.matrix_linear_nonempty_lem_12 _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).2 ▸ h1 u hu _⟩

section
variable {σ L : Type} [Field L] [CharZero L] {T : σ → L} {l : ℕ} {ζ : ℤ → L} {U : ArtinGaloisFramesNs g → L}
theorem artin_galois_eq_lem_7138 (H : IsCoreArithmeticLtPred76) (hM : 0 < M) (hl : 0 < l) (j : L →+* ℂ) {c₀ : MatrixLinearNs1568 g M} {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g)
    (h1 : ∀ k, j (ζ k) = coreArithmeticDef_2886 (2 * l) k) (h2 : ∀ a, j (U a) = subsetEqualIndicator l c₀ τ a) {x : MatrixLinearNs1568 g M → L}
    (h3 : ∀ c, j (x c) = artin_galois_eq_lem_56 M c₀ τ c) : WittSubspaceNs1120 (2 * (l : ℤ)) ζ U ∧
      ∀ (b : ArtinGaloisFramesNs g) (c : MatrixLinearNs1568 g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → U ((l : ℤ) • b) = x c :=
  ⟨CoreArithmeticInjNs.matrix_linear_prop_of_inj_lem_34 j j.injective (by simp only [h1, h2]; exact artin_galois_prop_lem_422 H hl c₀ hτ),
    fun b c hc => j.injective (by rw [h2, h3, complex_analytic_eq_lem_556 hM hl hc])⟩
theorem artin_galois_prop_lem_2044 (hM : 0 < M) (h4 : 4 ∣ M) (hl : 0 < l) (S : WittSubspaceNs1120 (2 * (l : ℤ)) ζ U) {D : ℕ} {B : ℝ}
    (h : ∀ (b : ArtinGaloisFramesNs g) (c : MatrixLinearNs1568 g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → CoreArithmeticNs1650 T (U ((l : ℤ) • b)) D B) :
    (∀ k, CoreArithmeticNs1650 T (ζ k) 0 1) ∧ ∀ a, CoreArithmeticNs1650 T (2 ^ g * U a) D (2 ^ g * 2 ^ g * B) := by
  obtain ⟨a1, a2⟩ := complex_analytic_mem_lem_80 hM h4 (by omega) S _ fun b c hc => (h b c hc).1
  have a3 : ∀ a, U a ∈ mvpolyPolyDef_588 T := fun a => witt_subspace_mem_lem_138 (N := 2 ^ g) (by positivity) (by exact_mod_cast a2 a)
  have h0 : 2 * (l : ℤ) ≠ 0 := by omega
  have S' : ∀ φ : mvpolyPolyDef_588 T →+* ℂ, WittSubspaceNs1120 (2 * (l : ℤ)) (fun k => val φ (ζ k)) fun a => val φ (U a) := fun φ => by
    simp only [CurveReduction.artin_galois_eq_lem_2930 φ (a3 _), CurveReduction.artin_galois_eq_lem_2930 φ (CurveReduction.artin_galois_mem_lem_1018 (a1 _))]
    exact CoreArithmeticInjNs.matrix_linear_eq_lem_11118 (CoreArithmeticInjNs.matrix_linear_prop_of_inj_lem_34 (mvpolyPolyDef_588 T).subtype Subtype.val_injective S) φ
  have z : ∀ (φ : mvpolyPolyDef_588 T →+* ℂ) k, ‖val φ (ζ k)‖ = 1 := fun φ k =>
    norm_eq_one_of_pow_eq_one (CoreArithmeticInjNs.core_arithmetic_ne_zero_lem_2 (S' φ) k) (by have := Int.natAbs_pos.2 h0; positivity)
  refine ⟨fun k => ⟨a1 k, fun φ ρ _ _ => by simp [z]⟩, fun a => ⟨a2 a, fun φ ρ h1 h2 => ?_⟩⟩
  have b := CoreArithmeticInjNs.artin_galois_le_lem_16 (S' φ) h0 (B := B * ρ ^ D) (fun x => by
    obtain ⟨c, b, k, e, hc⟩ := complex_analytic_exists_lem_40 hM h4 ((2 : ℤ) • x)
    obtain ⟨j, hj⟩ := complex_analytic_exists_lem_118 (S' φ) b k
    rw [mul_comm 2, mul_smul, e]
    refine (congrArg norm hj).trans_le ?_
    rw [norm_mul, z, one_mul]; exact (h b c hc).2 φ ρ h1 h2) a
  have e : (2 : L) ^ g = ((2 ^ g : ℕ) : L) := by push_cast; rfl
  rw [e, CurveReduction.artin_galois_mem_lem_24 φ (natCast_mem _ _) (a3 a), CurveReduction.sum_mem_lem, norm_mul, mul_assoc, mul_assoc]
  simpa using b
theorem artin_galois_mem_lem_952 {K : Type} [Field K] [Algebra K L] (hl : 0 < l) (S : WittSubspaceNs1120 (2 * (l : ℤ)) ζ U) (E : IntermediateField K L)
    (h1 : ζ 1 ∈ E) (h2 : ∀ a : artinGaloisDef_1040 g → Fin (4 * l), U (fun i => (a i : ℕ)) ∈ E) : (∀ k, ζ k ∈ E) ∧ ∀ a, U a ∈ E := by
  have a1 : ∀ k : ℕ, ζ k ∈ E := fun k => by rw [← mul_one (k : ℤ), CoreArithmeticInjNs.abs_eq_lem_578 S]; exact pow_mem h1 k
  have a2 : ∀ k, ζ k ∈ E := fun k => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact a1 k
    · rw [eq_inv_of_mul_eq_one_right (CoreArithmeticInjNs.matrix_linear_eq_lem_6748 S k)]; exact inv_mem (a1 k)
  refine ⟨a2, fun a => ?_⟩
  have h0 : (0 : ℤ) < 4 * l := by omega
  have : ∀ i, ∃ (b : Fin (4 * l)) (k : ℤ), a i = (b : ℕ) + 2 * (2 * l) * k := fun i => by
    have p := Int.emod_nonneg (a i) h0.ne'
    have q := Int.emod_lt_of_pos (a i) h0
    refine ⟨⟨(a i % (4 * l)).toNat, by omega⟩, a i / (4 * l), ?_⟩
    rw [Int.toNat_of_nonneg p]; linear_combination -Int.emod_add_mul_ediv (a i) (4 * l)
  choose b k e using this
  rw [show a = (fun i => ((b i : ℕ) : ℤ)) + (2 * (2 * (l : ℤ))) • k from funext e, S.convex_measure_exists_lem_240]
  exact mul_mem (a2 _) (h2 b)
end
theorem artin_galois_le_lem_146 (g m : ℕ) : ∃ c : ℕ, ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := CoreArithmeticNs4000.convex_measure_eq_lem_7308 (by positivity) (CoreArithmeticNs4000.core_arithmetic_eq_lem_826 hW (Nat.cast_nonneg l) (CoreArithmeticNs4000.matrix_linear_exists_lem_1464 hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast CoreArithmeticNs4000.submodule_abs_le_lem_32 hW (CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW (CoreArithmeticNs4000.matrix_linear_exists_lem_1464 hW (m + 1)) (CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast CoreArithmeticNs4000.submodule_abs_le_lem_32 hW (CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW (CoreArithmeticNs4000.matrix_linear_exists_lem_1464 hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem artin_galois_eq_lem_9628 (H : IsCoreArithmeticLtPred76) : IsPolynomialRingsExistsPred418 := by
  intro g M m n h_norm_lt_hyp_22 hM
  obtain ⟨c, hc⟩ := artin_galois_le_lem_146 g m
  refine ⟨c, fun L _ _ _ I c₀ S X Z T ξ ev N l G CoreArithmeticNs2062 hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ h_norm_lt_hyp_22
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := artin_galois_eq_lem_7138 H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := artin_galois_eq_lem_7138 H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := artin_galois_prop_lem_2044 hM h4 hl (CoreArithmeticInjNs.matrix_linear_eq_lem_6698 s1 N) fun b c hc => by rw [s2 b c hc]; exact CoreArithmeticNs2062.hs _
  obtain ⟨-, p'⟩ := artin_galois_prop_lem_2044 hM h4 hl (CoreArithmeticInjNs.matrix_linear_eq_lem_6698 t1 N) fun b c hc => by rw [t2 b c hc]; exact CoreArithmeticNs2062.hs _
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := hc X l hX
  have convexMeasureDef_106 : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two polynomial_rings_not_lem_24
  let x : (Fin m ⊕ Unit) ⊕ ((artinGaloisDef_1040 g → Fin (4 * l)) ⊕ (artinGaloisDef_1040 g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a CoreArithmeticNs2062.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artin_galois_mem_lem_952 hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, polynomial_rings_eq_lem_3516⟩ := artin_galois_mem_lem_952 hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ CoreArithmeticNs2062.pos (hx (.inl (.inl i))), mvpoly_poly_eq_lem_1986 k, polynomial_rings_eq_lem_4406 a, polynomial_rings_eq_lem_3516 a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (CoreArithmeticNs2062.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) convexMeasureDef_106
    · exact (p' _).mono (by omega) convexMeasureDef_106

end MatrixLinearNs2372.ComplexAnalyticNs108.R
