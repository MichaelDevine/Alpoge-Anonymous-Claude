import Proofs.MatrixLinear.MatrixLinearNs192SubmoduleLe46

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs192
open MatrixLinearNs2372 Matrix MvPolynomial ArtinGaloisNs298
open CoreArithmeticNs1418 (ContainsSpecialLinear E PolynomialRingsNs2300 PolynomialRingsNs232 Le matrix_linear_eq_lem_192 matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_4468 core_arithmetic_le_lem_5820 abs_le_lem_1444)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem log_card_sum_le_lem (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) (bl' : MatrixLinearStruct158) (al : IsPolynomialRingsLePred130) {j M M' v D : ℕ} (L : MatrixLinearNs2280 g M) (L' : MatrixLinearNs2280 g M')
    (h_step_hyp_24636 : ∀ i ≤ j, MatrixLinearNs2280 (g * i) M') {ι : tensorLiouvilleDef_74 g r M → tensorLiouvilleDef_74 g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {V : Set (ArtinGaloisNs1088 (g + r))}
    {𝔩 : Lie (g + r)} {τ₀} (n : ArtinGaloisNs1668 𝔩 τ₀) (hV : V ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔩 τ₀)) (K : Subfield ℂ) [Countable K]
    {y : ArtinGaloisNs1088 (g + r) → Fin v → ℂ} {ok : ArtinGaloisNs1088 (g + r) → Prop} (IsPrimeCardLePred : ∀ φ, ArtinGaloisNs40 D φ → (∃ u, φ u ≠ 0) → ∃ W, LinearRecurrenceNs128 M W ∧ W ⊆ V ∧
      polynomial_rings_prop_lem_664 M W < polynomial_rings_prop_lem_664 M V ∧ ∃ (Θ : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ) (e : ℕ), Θ.IsHomogeneous e ∧ (∃ T ∈ W, eval (co M T) Θ ≠ 0) ∧
        ∀ T, eval (co M T) Θ ≠ 0 → ok T ∧ φ (y T) ≠ 0) : ∀ m ≤ j, ∀ Φ : (Fin m × Fin v → ℂ) → ℂ, ArtinGaloisNs40 D Φ → (∃ u, Φ u ≠ 0) →
      ∃ p : Fin m → ArtinGaloisNs1088 (g + r), (∀ i, p i ∈ V ∧ p i ∈ submoduleAbsDef 𝔩 τ₀ ∧ ok (p i)) ∧ Φ (fun x => y (p x.1) x.2) ≠ 0 ∧
        ∑ i, finrankDef_12 (𝔩 ⊓ submoduleDef_14 (p i)) (p i) + m * (matrixLinearDef_510 M V + 1) ≤ m * finrankDef_12 𝔩 τ₀ + artinGaloisDef_56 K (co M' (matrixLinearDef_486 m p)) := by
  obtain ⟨⟨𝒯, mvpolyPolyDef_182⟩, -⟩ := b.val_fld_2890 g r M _ _ L.good
  obtain ⟨⟨h_step_hyp_59978, prop_fld_1252⟩, -⟩ := b.val_fld_2890 g r M' _ _ L'.good
  intro m
  induction m with
  | zero => exact fun _ Φ _ ⟨u, hu⟩ => ⟨Fin.elim0, fun i => i.elim0, (congrArg Φ (funext fun x => x.1.elim0)).trans_ne hu, by simp⟩
  | succ m ih =>
    rintro hm Φ hΦ ⟨u, hu⟩
    obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := ih (by omega) _ ((matrix_linear_eq_lem_3294 hΦ).1 _) ⟨_, (congrArg Φ (matrix_linear_le_lem_340 u)).trans_ne hu⟩
    obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, Θ, e, t1, ⟨T, t2, matrix_linear_le_lem_2088⟩, matrix_linear_lt_lem_352⟩ := IsPrimeCardLePred _ ((matrix_linear_eq_lem_3294 hΦ).2 _) ⟨_, p2⟩
    obtain ⟨π, hπ⟩ := (bl' g r m M').1
    have ms := (hπ p fun i => (p1 i).2.1.1).1
    have := C.polynomial_rings_eq_lem_6862 K (co M' (matrixLinearDef_486 m p))
    have IsTensorLiouvilleLePred := artin_galois_eq_lem_8974 (K := polynomialRingsDef_528 K (co M' (matrixLinearDef_486 m p))) (Set.countable_range fun d => Θ.coeff d)
    obtain ⟨q', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (G.f.val_fld_3504 _ _ _ _ _ mvpolyPolyDef_182).1 W _ abelianHeightsDef_260 (Set.countable_coe_iff.1 IsTensorLiouvilleLePred)
    obtain ⟨γ, hγ, q, hq, rfl⟩ := hV (complexAnalyticDef_38 witt_subspace_eq_lem_336)
    have pr := (((b.val_fld_5832 g r M _ _ L.good).mem γ).1 hγ).2 q hq.1
    rw [artin_galois_eq_lem_7520 _ pr] at core_arithmetic_exists_lem_182
    have matrix_linear_ne_zero_lem_334 := (OptimalSubvarieties.PolynomialRingsNs58.witt_subspace_mem_lem_272 abelianHeightsDef_260.1 hq.1 (OptimalSubvarieties.PolynomialRingsNs58.computable_eq_lem_108 abelianHeightsDef_260.1 witt_subspace_eq_lem_336) pr).1 witt_subspace_eq_lem_336
    obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := matrix_linear_lt_lem_352 q fun z => matrix_linear_le_lem_2088 ((core_arithmetic_exists_lem_182 t2).2 _ ⟨e, Θ, t1, fun d => artin_galois_le_lem_1874 ⟨d, rfl⟩, rfl⟩ z)
    obtain ⟨-, g2, coreArithmeticDef_2204⟩ := L.gen r (sum_eq_lem_12 (polynomialRingsDef_528 K (co M' (matrixLinearDef_486 m p))) (Set.range fun d => Θ.coeff d)) inferInstance q hq.1
    have r1 := coreArithmeticDef_2204 W matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_182
    have r2 : matrixLinearDef_510 M W ≤ _ := ((G.f.val_fld_2810 _ _ _ (G.f.val_fld_4112 _ _ _ _ _ mvpolyPolyDef_182).1).2.2.2.1 _ _ core_arithmetic_exists_lem_182).trans (g2.le.trans
      ((((k.hRK _ _ _ _ _ (mvpolyPolyDef_182.ne q hq.1) (mvpolyPolyDef_182.ne q hq.1)).2.2.2 _ artin_galois_le_lem_1796).1).trans
      (artin_galois_le_lem_2340 k.hRK (prop_fld_1252.ne q hq.1) (mvpolyPolyDef_182.ne q hq.1) fun c c' => artin_galois_prop_lem_440 (by rw [hι, hι]; exact matrix_linear_mem_lem_1694 _ _ _ _))))
    have matrix_linear_le_lem_238 := al.2 _ _ g r M' K (h_step_hyp_24636 m (by omega)) L' _ ms q hq.1
    have matrix_linear_le_lem_1950 := artinGaloisDef_450 l L n hV hq
    refine ⟨Fin.snoc p q, fun i => ?_, ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ⟨complexAnalyticDef_38 matrix_linear_ne_zero_lem_334, hq, matrix_linear_le_lem_2040⟩
      | cast i => rw [Fin.snoc_castSucc]; exact p1 i
    · rw [← matrix_linear_le_lem_340 fun x => _]
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using polynomial_rings_le_lem_1078
    · have : matrixLinearDef_486 (m + 1) (Fin.snoc p q) = zmodDef_96 (matrixLinearDef_486 m p) q := by rw [matrixLinearDef_486, Fin.init_snoc, Fin.snoc_last]
      have val_fld_864 : artinGaloisDef_56 K (co M' (matrixLinearDef_486 m p)) + artinGaloisDef_56 (polynomialRingsDef_528 K (co M' (matrixLinearDef_486 m p))) (co M' q) ≤ artinGaloisDef_56 K (co M' (matrixLinearDef_486 (m + 1) (Fin.snoc p q))) := by
        rw [this]; exact matrix_linear_le_lem_238
      simp only [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,    Nat.succ_mul]
      omega

end OptimalSubvarieties.MatrixLinearNs192
