import Proofs.ComplexAnalytic.ProjectiveVarietiesLam
import Proofs.ArtinGalois.ATensorLiouville6
import Proofs.MatrixLinear.PolynomialRingsNs58MatrixLinearExists
import Proofs.PolynomialRings.ArtinGaloisNs298PolynomialRingsNs256

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.ProjectiveVarieties
open Matrix Complex MvPolynomial Filter Topology
open MatrixLinearNs2372 OptimalSubvarieties MatrixLinearNs2372.MatrixLinearNs1854.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem mvpoly_poly_eq_lem_2588 {μ κ : Type} {n e : ℕ} (j : Fin n → κ → μ) (β : Fin (n + 1) → κ →₀ ℕ) (h : ∀ l, (β l).degree = e) :
    ∃ F : MvPolynomial (μ ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) e ∧
      (∀ (t : μ ⊕ κ → ℂ) (ρ : ℝ), (∀ i, ‖t i‖ ≤ ρ) → ‖aeval t F‖ ≤ (n + 1).factorial * ρ ^ (e * (n + 1))) ∧
      ∀ ρ : μ → ℂ, ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous e ∧ ∀ x, aeval (Sum.elim ρ x) F = eval x P ∧ eval x P =
        (of fun a l => eval (Fin.cons (α := fun _ => κ → ℂ) x (fun a => ρ ∘ j a) a) (monomial (β l) 1)).det := by
  let v : Fin (n + 1) → κ → μ ⊕ κ := Fin.cons Sum.inr fun a => Sum.inl ∘ j a
  have e1 : ∀ t : μ ⊕ κ → ℂ, aeval t (of fun a l => rename (v a) (monomial (β l) (1 : ℤ))).det =
      (of fun a l => eval (t ∘ v a) (monomial (β l) 1)).det := fun t => by
    rw [AlgHom.map_det]
    congr 1
    ext a l
    simp [aeval_rename, aeval_monomial, eval_monomial]
  refine ⟨(of fun a l => rename (v a) (monomial (β l) 1)).det, ?_, fun t ρ ht => ?_, fun ρ => ⟨∑ l : Fin (n + 1), C ((-1) ^ (l : ℕ) *
    (of fun a k => eval (ρ ∘ j a) (monomial (β (l.succAbove k)) 1)).det) * monomial (β l) 1, IsHomogeneous.sum _ _ _
      fun l _ => (isHomogeneous_monomial 1 (h l)).C_mul _, fun x => ?_⟩⟩
  · rw [← det_transpose, det_apply']
    refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
    convert (IsWeightedHomogeneous.prod Finset.univ _ (Fin.cons e 0) fun a _ => ?_).C_mul (Equiv.Perm.sign σ : ℤ)
    · simp
    · simp [Fin.sum_univ_succ]
    · rw [transpose_apply, of_apply, rename_monomial]
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
      cases a using Fin.cases <;> simp [v, ← h (σ 0), Finsupp.degree_apply, Finsupp.sum]
  · rw [e1, pow_mul]
    refine (det_le (abv := NormedField.toAbsoluteValue ℂ) (x := ρ ^ e) fun a l => ?_).trans_eq (by simp)
    show ‖eval (t ∘ v a) (monomial (β l) 1)‖ ≤ _
    rw [eval_monomial, one_mul, Finsupp.prod, norm_prod, ← h l, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (ht _) _)
  · refine (and_iff_right_of_imp fun h => ?_).2 ?_
    · rw [h, e1]
      congr 1
      ext a l
      cases a using Fin.cases <;> rfl
    · rw [det_succ_row_zero, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, eval_C, mul_right_comm]; rfl

theorem val_exists_of_deriv_coeff_lem (c1 : MatrixLinearNs790.SchemesCurvesNs34) {M n e d η R : ℕ} {V : Set (ArtinGaloisNs1088 (g + r))} (hV : CoreArithmeticNs1418.PolynomialRingsNs2300 (absDef_574 g r) (OptimalSubvarieties.co M) Set.univ e V)
    {p : Fin n → ArtinGaloisNs1088 (g + r)} (hp : ∀ j, p j ∈ V) (h0 : ∀ k ≤ e, ∀ P : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ, P.IsHomogeneous k →
      (∀ j, eval (OptimalSubvarieties.co M (p j)) P = 0) → ∀ T ∈ V, eval (OptimalSubvarieties.co M T) P = 0)
    (ar : ∀ j, ∃ (k : MatrixLinearNs1854.AlgClosureLoc10) (s : ℂ), (FiniteDimensional ℚ k ∧ Module.finrank ℚ k ≤ d) ∧ s ≠ 0 ∧ ∀ i, s * OptimalSubvarieties.co M (p j) i ∈ k ∧
      IsIntegral ℤ (s * OptimalSubvarieties.co M (p j) i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * OptimalSubvarieties.co M (p j) i)‖ ≤ Real.exp η)
    (b : n * Fintype.card (tensorLiouvilleDef_74 g r M) * (η + 1) + (d ^ n + ((n + 1).factorial + e * (n + 1))) ≤ R) :
    ∃ μ ≤ R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ tensorLiouvilleDef_74 g r M) ℤ)), CoreArithmeticNs1386 R 𝒢 ∧ ArtinGaloisNs1916 ρ R R ∧
      V = TensorLiouvilleUltraNs (absDef_574 g r) (OptimalSubvarieties.co M) 𝒢 ρ := by
  choose k s linear_recurrence_eq_lem_486 s0 linear_recurrence_eq_lem_500 using ar
  obtain ⟨𝒢, g1, g2⟩ := hV
  obtain ⟨μ, hμ, ⟨E⟩⟩ : ∃ μ, μ = n * Fintype.card (tensorLiouvilleDef_74 g r M) ∧ Nonempty (Fin n × tensorLiouvilleDef_74 g r M ≃ Fin μ) :=
    ⟨_, rfl, ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin])⟩⟩
  rw [← hμ, mul_add_one] at b
  let ρ : Fin μ → ℂ := fun i => s (E.symm i).1 * OptimalSubvarieties.co M (p (E.symm i).1) (E.symm i).2
  refine ⟨μ, by omega, ρ, {F | CoreArithmeticNs1386 R {F} ∧ ∀ T ∈ V, aeval (Sum.elim ρ (OptimalSubvarieties.co M T)) F = 0}, fun F h => h.1 F rfl, ?_,
    Set.Subset.antisymm (fun T h => ⟨(g2.le h).1, fun F a => a.2 T h⟩) fun T h => g2.ge ⟨h.1, fun P a => by_contra fun x => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := matrix_card_le_lem_2 k linear_recurrence_eq_lem_486 Finset.univ
    have m : ∀ i, ρ i ∈ Finset.univ.sup k := fun i => Finset.le_sup (f := k) (Finset.mem_univ _) (linear_recurrence_eq_lem_500 _ _).1
    generalize Finset.univ.sup k = K at a1 a2 m
    have : NumberField K := {}
    rw [Finset.card_fin] at a2
    refine ⟨K, this, fun i => ⟨_, m i⟩, by omega, fun _ => rfl, (div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos)).2
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => val_iff_lem_104 (η := η) ((isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom
        Subtype.val_injective).1 (linear_recurrence_eq_lem_500 _ _).2.1) η.cast_nonneg fun φ => ?_).trans ?_)⟩
    · obtain ⟨σ, hσ⟩ := MatrixLinearNs790.polynomial_rings_eq_lem_2162 c1 K φ.toRatAlgHom
      exact (congrArg _ (hσ _).symm).trans_le ((linear_recurrence_eq_lem_500 _ _).2.2 σ)
    · rw [Finset.card_fin, nsmul_eq_mul, mul_left_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) (Nat.cast_nonneg _)
  obtain ⟨⟨m, m1, log_sum_prod_exists_lem⟩, -⟩ := g1 P a
  obtain ⟨c, j, β, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := mvpolyPolyMvpolyDef (fun j => s j • OptimalSubvarieties.co M (p j)) _ log_sum_prod_exists_lem (fun j => by
    rw [submodule_eq_lem_242 log_sum_prod_exists_lem, (g2.le (hp j)).2 P a, mul_zero]) x
  obtain ⟨F, f1, f2, linear_recurrence_eq_lem_228⟩ := mvpoly_poly_eq_lem_2588 (fun a i => E (j a, i)) β a2
  obtain ⟨P', linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := linear_recurrence_eq_lem_228 ρ
  have e : (fun a => ρ ∘ fun i => E (j a, i)) = (fun j => s j • OptimalSubvarieties.co M (p j)) ∘ j := by ext; simp [ρ]
  rw [e] at linear_recurrence_eq_lem_836
  rw [Fintype.card_fin] at a1
  refine polynomial_rings_le_lem_1128 ((linear_recurrence_eq_lem_836 _).2.symm.trans ((linear_recurrence_eq_lem_836 _).1.symm.trans (h.2 F ⟨?_, fun T' h' => (linear_recurrence_eq_lem_836 _).1.trans (h0 m m1 P' linear_recurrence_eq_lem_228 (fun i =>
    (mul_eq_zero.1 ((submodule_eq_lem_242 linear_recurrence_eq_lem_228 _ _).symm.trans ((linear_recurrence_eq_lem_836 _).2.trans (a3 i)))).resolve_left (pow_ne_zero _ (s0 i))) T' h')⟩)))
  rintro _ rfl
  have := Nat.factorial_le (Nat.succ_le_succ a1)
  have := Nat.mul_le_mul m1 (Nat.succ_le_succ a1)
  exact ⟨fun t y core_arithmetic_le_lem_1694 y2 => (f2 t y y2).trans (mul_le_mul (CoreArithmeticNs1418.card_le_lem_830 (Nat.cast_le.2 (by
    simp only [Nat.succ_eq_add_one] at *; omega))).le (pow_le_pow_right₀ core_arithmetic_le_lem_1694 (by
    simp only [Nat.succ_eq_add_one] at *; omega)) (by positivity) (by positivity)), m, f1⟩

theorem primeSpectrumIdealPrimeDef (fx : CoreArithmeticNs1418.SchemesCurvesNs450) (f : MatrixLinearNs1854.Frame) (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (fb : IsFinrankExistsPred178) (h_step_hyp_13284 : CoreArithmeticNs1418.AbelianHeightsStruct110) (ms : IsAbsExistsPred32) (al : IsMvpolyPolyFinrankLePred10 6)
    (go : IsWittSubspaceEqPred1046) (cn : IsMvpolyPolyTotDegEqZeroPred) (dg : IsNcardAbsLePred32) : IsMvpolyPolyExistsPred220 := by
  intro g M lv r R scheme_eq_lem_284 𝔥 T h sz
  have lo : ∀ k ≤ 8, ConvexMeasureSitesNs k g M := fun k e => ⟨lv.1, (Nat.factorial_dvd_factorial (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 e _)).trans lv.2⟩
  have core_arithmetic_le_lem_4034 := lo 6 (by norm_num)
  have artinGaloisDef_1108 := go g M core_arithmetic_le_lem_4034
  have A := artinGaloisDef_1108.pure.1.1.mono scheme_eq_lem_284.1
  have coreArithmeticDef_2492 := fb.val_fld_5832 g r M _ _ artinGaloisDef_1108.good
  obtain ⟨hR, hκ⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_2772 A
  have hr := (Nat.le_add_left r g).trans scheme_eq_lem_284.2
  have MatrixLinearNs1918 := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 0 R
  have card_le_lem_444 : Fintype.card (tensorLiouvilleDef_74 g r M) ≤ CoreArithmeticNs1418.E 1 R := by
    rw [Fintype.card_prod, Fintype.card_option, show Fintype.card (MatrixLinearNs1568 g M) = M ^ (2 * g) by simp [two_mul]]
    refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Fintype.card_subtype_le _) 1)).trans (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR ?_)
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := A.le.2
    repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14
  obtain ⟨e, e1, cut⟩ : ∃ e ≤ CoreArithmeticNs1418.E 33 R, CoreArithmeticNs1418.PolynomialRingsNs2300 (absDef_574 g r) (OptimalSubvarieties.co M) Set.univ e (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef 𝔥 T)) := by
    obtain ⟨_, finrankDef_12⟩ := (fb.val_fld_2890 g r M _ _ artinGaloisDef_1108.good).1
    obtain ⟨D, ε, d1, d2⟩ := PolynomialRingsNs58.core_arithmetic_prop_of_matrix_norm_lem l.val_fld_3830 coreArithmeticDef_2492 finrankDef_12
    have n1 : D.n ≤ CoreArithmeticNs1418.E 1 R := (Fintype.card_fin _).ge.trans ((Fintype.card_congr ε).trans_le card_le_lem_444)
    have sp : D.PolynomialRingsNs272 (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef 𝔥 T)) := ⟨𝔥, T, h, LieSubalgebra.lieSpan_le.2 (by
      rintro _ ⟨S, rfl, rfl⟩; simp), rfl⟩
    obtain ⟨𝒢, g1, g2⟩ := ArtinGaloisNs298.A.card_prop_lem_8 fx D.model ((al g M core_arithmetic_le_lem_4034 r ⊥ D).1.sub _ sp).1 (ω := CoreArithmeticNs1418.E 32 R)
      (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 31) hR (by rw [Fintype.card_fin]; have := CoreArithmeticNs1418.up (k := 31) n1; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)) fun c => ((dg g M (lo 7 (by norm_num)) r ⊥ D _
        ⟨⟨CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 scheme_eq_lem_284.1, CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 scheme_eq_lem_284.2⟩, n1, fun i => (d1 i).trans_le (le_trans (by norm_num) (hR.E 1)), bot_le⟩ R).2 _ sp
        ⟨𝔥, T, h, sz, rfl⟩ c).imp fun P ⟨a, ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, b⟩, d⟩ => ⟨a, ⟨⟨k, linear_recurrence_eq_lem_486.trans (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 31) hR (by
          have := (CoreArithmeticNs1418.abs_le_lem_1444 30 1 R).le; have := CoreArithmeticNs1418.up (k := 31) MatrixLinearNs1918; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)), linear_recurrence_eq_lem_500⟩, b⟩, d⟩
    refine ⟨_, ?_, rename ε '' 𝒢, Set.forall_mem_image.2 fun P a => ⟨(g1 P a).1.imp fun k b =>
      ⟨b.1, b.2.rename_isHomogeneous⟩, fun _ => trivial⟩, g2.trans ?_⟩
    · exact CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 32) hR (by rw [ArtinGaloisNs298.A.IsCoreArithmeticLePred110, Fintype.card_fin]; have := le_refl (CoreArithmeticNs1418.E 32 R); have := CoreArithmeticNs1418.up (k := 32) n1; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)
    · simp only [Set.forall_mem_image, eval_rename, Function.comp_def, ← d2]
      rfl
  obtain ⟨c, -, -, -, c0, hcR, -, red, -⟩ := CoreArithmeticNs1418.exp_norm_sum_exists_lem A
  obtain ⟨a, a1, ms⟩ := ms g r c c0 R hR hκ hr hcR
  have a2 : (R + 2) ^ a ≤ CoreArithmeticNs1418.E 11 R := CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 10) hR (by have := CoreArithmeticNs1418.up (k := 10) MatrixLinearNs1918; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)
  have matrix_linear_le_lem_2338 : ∀ {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ}, MatrixLinearNs1724 U N → N ≤ N' → MatrixLinearNs1724 U N' := fun h e =>
    h.trans (Submodule.span_mono fun A ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (Nat.cast_le.2 e), z⟩)
  have mv : ∀ (𝔨 : Lie (g + r)) T, OptimalSubvarieties.ConvexMeasureNs1540 𝔨 T → MatrixLinearNs466 𝔨 R → ∃ γ 𝔩, MatrixLinearNs1276 γ ∧ IsSubmoduleMatrixAbsLePred c (arithmeticAction γ.1 T) ∧ MatrixLinearNs466 𝔩 R ∧
      OptimalSubvarieties.ConvexMeasureNs1540 𝔩 (arithmeticAction γ.1 T) ∧ arithmeticAction γ.1 '' OptimalSubvarieties.submoduleAbsDef 𝔨 T = OptimalSubvarieties.submoduleAbsDef 𝔩 (arithmeticAction γ.1 T) := fun 𝔨 T h sz => by
    obtain ⟨γ, i, m⟩ := (l.val_fld_1226 g r).2.2.2.2.2.2 c red T h.1
    obtain ⟨𝔩, val_lt_lem_128⟩ := matrix_linear_exists_lem_996 G γ 𝔨
    obtain ⟨t1, -, t2⟩ := matrix_linear_dvd_lem_14 G l i val_lt_lem_128
    exact ⟨γ, 𝔩, i, m, t1 _ sz, (t2 T h.1).2.1 h, (t2 T h.1).2.2.1⟩
  obtain ⟨T₁, h₁, hx⟩ : ∃ T₁, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T₁ ∧ ∀ γ, MatrixLinearNs1276 γ → IsSubmoduleMatrixAbsLePred c (arithmeticAction γ.1 T₁) → ∀ i j,
      |artinGaloisDef_132 (tau_2 (arithmeticAction γ.1 T₁)) i j| ≤ CoreArithmeticNs1418.E 33 R := by
    obtain ⟨γ, 𝔩, i, m, s, x, y⟩ := mv 𝔥 T h sz
    obtain ⟨q, v₀, s₀, h_step_hyp_27536, -, -, u1, -, -, val_lt_lem_128, -, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, -⟩ := ms 𝔩 _ R m (x.matrix_linear_prop_lem_2132 l) s
    obtain ⟨-, d1, d2⟩ := polynomial_rings_exists_lem_222 f l ((u1.map _).smul _) val_lt_lem_128 (core_arithmetic_eq_lem_20322 x) x
    obtain ⟨τ, v, S, -, z, z'⟩ := d1 _ x
    have submoduleDef_184 : ∀ (τ : ArtinGaloisNs1088 g) (v : MatrixLinearNs2262 g r ℝ) s, tau_2 (IsConvexMeasureExistsPred2 τ v s) = τ := fun _ _ _ => by ext; simp [tau_2, IsConvexMeasureExistsPred2]
    obtain ⟨τ₁, abelianHeightsDef_260, complexAnalyticDef_38⟩ := ArtinGaloisStruct12 f c0 (hR.E 11) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 11 hκ) (CoreArithmeticNs1418.core_arithmetic_le_lem_154 11 hcR) z.1 (submoduleDef_184 τ _ _ ▸ z' ▸ m.2.1)
      fun A hA => Submodule.span_mono (by
        rintro A ⟨x, B, y, z⟩
        exact ⟨x, B, z.symm, fun i j => by exact_mod_cast y i j⟩) (matrix_linear_le_lem_2338 wittMvpolyPolyDef_84 a2 hA)
    obtain ⟨T₁, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := y.ge (x.artin_galois_iff_lem_678.2 (d2 τ₁ 0 0 isSymm_zero ⟨abelianHeightsDef_260, zero_mem _, zero_mem _⟩))
    refine ⟨T₁, h.artin_galois_iff_lem_678.1 matrix_linear_le_lem_2040, fun δ i' m' => ?_⟩
    obtain ⟨P, hP⟩ := (l.val_fld_346 g r).2.1
    have core_arithmetic_le_lem_2850 := (hP _).1 (P.mul_mem ((hP _).2 i') ((hP _).2 (matrix_linear_eq_lem_3084 l i)))
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.val_fld_346 g r).2.2.1 _ core_arithmetic_le_lem_2850
    have := (polynomial_rings_mem_lem_434 f l.val_fld_1226 (polynomial_rings_eq_lem_670 l.val_fld_346 core_arithmetic_le_lem_2850 e) e (polynomial_rings_mem_lem_578 G l i matrix_linear_le_lem_2040.1)).2.1
    rw [← core_arithmetic_eq_lem_24950 G l i core_arithmetic_le_lem_2850 matrix_linear_le_lem_2040.1, inv_mul_cancel_right, polynomial_rings_le_lem_1078, submoduleDef_184] at this
    rw [CoreArithmeticNs1418.abs_le_lem_1444] at complexAnalyticDef_38
    exact fun a b => CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (this ▸ complexAnalyticDef_38 γ₀ (this ▸ m'.2.1) a b)
  obtain ⟨γ, 𝔩, i, m, s, x, y⟩ := mv 𝔥 T₁ h₁ sz
  obtain ⟨q, v₀, s₀, h_step_hyp_27536, q0, witt_subspace_eq_lem_336, u1, v1, v2, val_lt_lem_128, -, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872⟩ := ms 𝔩 _ R m (x.matrix_linear_prop_lem_2132 l) s
  replace a2 := CoreArithmeticNs1418.up (k := 33) a2
  obtain ⟨n, q', n1, polynomial_rings_not_lem_24, convexMeasureDef_106, p, p1, p2⟩ := measurableDef_6 f fb.hB1 h_step_hyp_13284 G l cn core_arithmetic_le_lem_4034 ⟨CoreArithmeticNs1418.core_arithmetic_le_lem_5026 33 scheme_eq_lem_284.1, CoreArithmeticNs1418.core_arithmetic_le_lem_5026 33 scheme_eq_lem_284.2⟩
    (A.mono (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 33 R)) coreArithmeticDef_2492 q0 (witt_subspace_eq_lem_336.trans a2) u1 (fun i j => (v1 i j).trans (by exact_mod_cast a2))
    (fun i j => (v2 i j).trans (by exact_mod_cast a2)) val_lt_lem_128 (core_arithmetic_eq_lem_20322 x) (matrix_linear_le_lem_2338 wittMvpolyPolyDef_84 a2) (matrix_linear_le_lem_2338 u4 a2) (matrix_linear_le_lem_2338 h_lt_hyp_1872 a2) x (hx γ i m)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at n1 convexMeasureDef_106 p1
  choose p' matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 using fun j => y.ge (x.artin_galois_iff_lem_678.2 (p1 j).1)
  rw [h.closed_eq_lem_28 h₁] at matrix_linear_le_lem_2040 y
  have submoduleDef_162 := (go g (M * (2 * q')) ⟨Nat.mul_pos lv.1 (by omega), core_arithmetic_le_lem_4034.2.mul_right _⟩).pure
  have polynomial_rings_le_lem_1608 : CoreArithmeticNs1418.E 95 (M * (2 * q')) ≤ CoreArithmeticNs1418.E 146 R := (CoreArithmeticNs1418.matrix_linear_le_lem_1746 95 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 50) hR (by
    have := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 50 A.le.1; have := CoreArithmeticNs1418.up (k := 50) convexMeasureDef_106; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))).trans_eq (CoreArithmeticNs1418.abs_le_lem_1444 95 51 R)
  refine val_exists_of_deriv_coeff_lem MatrixLinearNs1854.core_arithmetic_prop_lem_3652.val_fld_5610 cut (fun j => artin_galois_mem_lem_1248 _ (matrix_linear_le_lem_2040 j)) (fun k linear_recurrence_eq_lem_486 P hP H => ?_) (fun j => PolynomialRingsNs644.coreArithmeticDef_72 f fb.hB1
    (submoduleDef_162.1.1.mono polynomial_rings_le_lem_1608) (submoduleDef_162.2.mono polynomial_rings_le_lem_1608) ?_) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 179) hR (by
      have := CoreArithmeticNs1418.up (k := 179) n1; have := CoreArithmeticNs1418.up (k := 179) card_le_lem_444; have := CoreArithmeticNs1418.up (k := 179) e1; have := CoreArithmeticNs1418.up (k := 179) (CoreArithmeticNs1418.abs_le_lem_1444 9 146 R).le; have := CoreArithmeticNs1418.up (k := 179) (CoreArithmeticNs1418.abs_le_lem_1444 17 146 R).le; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
  · rintro _ ⟨δ, hδ, T', h', rfl⟩
    obtain ⟨P', r1, r2⟩ := mvpoly_poly_iff_lem_116 coreArithmeticDef_2492 i hP
    obtain ⟨t, -, ht⟩ := ((coreArithmeticDef_2492.mem δ).1 hδ).2 T' h'.1
    rw [ht, submodule_eq_lem_242 hP, (r2 T' h'.1 (polynomial_rings_mem_lem_578 G l i h'.1)).1 (p2 k (linear_recurrence_eq_lem_486.trans e1) P' r1 (fun j => polynomial_rings_le_lem_1078 j ▸
      (r2 _ (matrix_linear_le_lem_2040 j).1 (polynomial_rings_mem_lem_578 G l i (matrix_linear_le_lem_2040 j).1)).2 (H j)) _ (x.artin_galois_iff_lem_678.1 (y.le ⟨_, h', rfl⟩))), mul_zero]
  · have := (p1 j).2.arithmeticAction f l.val_fld_346 l.val_fld_1226 (matrix_linear_eq_lem_3084 l i)
    rw [← polynomial_rings_le_lem_1078, matrix_linear_eq_lem_4446 G l i (matrix_linear_le_lem_2040 j).1] at this
    exact ⟨this.1, this.2.1.imp fun t a => ⟨a.1, a.2.1, a.2.2.trans (Nat.cast_le.2 (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) R))⟩,
      this.2.2⟩

end ArtinGaloisNs298.ProjectiveVarieties
