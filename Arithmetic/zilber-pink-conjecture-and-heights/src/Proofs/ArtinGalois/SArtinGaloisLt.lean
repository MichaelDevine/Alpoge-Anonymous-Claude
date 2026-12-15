import Proofs.ArtinGalois.MatrixLinearNs1834SuppCoeffIff
import Proofs.MatrixLinear.SMatrixLinearMem

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.MatrixLinearNs1342.S
open Matrix Complex PureShimura.L PureShimura.LT.M
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 CoreArithmeticNs4008)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 matrix_linear_eq_lem_5424 ConvexMeasureCellNs6)
open LT.A (LinearRecurrenceNs94 CoreArithmeticNs226)
open Top.U (polynomialRingsDef_1212 mvpolyPolyMvpolyDef_106)
open PureShimuraBounds.MatrixLinearNs1292 (ArtinGaloisNs3068 SumStruct4 IsSubmoduleIffPred48 ArtinGaloisNs2522 IsMatrixCardExistsPred2 witt_subspace_le_of_fin_place_ideal_lem_2 abs_lt_lem_418 artin_galois_le_lem_900 up polynomial_rings_eq_lem_4406 mvpoly_poly_iff_lem_86 coeff_ne_zero_lem_18 polynomial_rings_eq_of_coeff_lem_18 artin_galois_eq_lem_796 artin_galois_eq_lem_6822 sum_le_lem_114 sum_prod_le_lem_38 sum_mem_lem_512 coeff_exists_lem_14 matrix_card_sum_le_lem matrix_eq_lem_2300 artin_galois_iff_lem_370 artin_galois_eq_lem_10188)
open PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs1834
open PureShimuraBounds.PolynomialRingsNs274 (polynomial_rings_le_lem_1476 polynomial_rings_le_lem_102 polynomial_rings_le_of_abs_lem_8 poly_coeff_nat_deg_ne_zero_lem polynomial_rings_eq_lem_1320)
variable {D : PolynomialRingsNs280} {J : IsPolynomialRingsEqPred490 D.n ℝ} {E : CoreArithmeticNs2402} {𝔉 𝔊 : ℕ → ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing
theorem artin_galois_lt_of_matrix_prod_lem {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.MatrixLinearNs946 D.L J E A ⊤) {ϖ s col} (matrix_eq_zero_lem_168 : J ∈ D.X) (cm : Lie.CombinatoricsGraphNs366 E) (matrixLinearDef_580 : P.Full)
    (w : MatrixLinearNs2862 A ϖ s col) : ∃ ρ, ArtinGaloisNs912 D J E (fun p : s => ∏ i, (-P.c i)⁻¹ ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (complexAnalyticDef_6 A ϖ s col Finset.univ) ρ ∧
      ((∀ i, ρ (P.e i) = MatrixLinearNs2500 s i ∧ ρ (P.f i) = (MatrixLinearNs2500 s i)ᵀ) ∧ ∀ x, (∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0) → ρ x = 0) ∧
      (∀ σ, ∃ q : ℚ, mvpoly_poly_coeff_ne_zero_lem ρ σ (mvpoly_poly_eq_lem_10 J) = diagonal fun p : s => I * (q - (p.1 ⬝ᵥ P.μ σ : ℤ))) ∧ ∀ i, ∃ N : ℕ, 0 < N ∧ ∀ σ,
        (mvpoly_poly_coeff_ne_zero_lem ρ σ (ad D.L ℂ (P.e i) *ᵥ P.f i) * mvpoly_poly_coeff_ne_zero_lem ρ σ (ad D.L ℂ (P.e i) *ᵥ P.f i)).trace =
          @ite _ (CoreArithmeticNs226 E σ.symm (.refl ℂ)) (Classical.dec _) N 0 := by
  have pt : J ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ matrix_eq_zero_lem_168
  have : LieAlgebra.IsKilling ℂ (G D.L) := LT.matrix_linear_eq_lem_12496 D.L ℂ pt
  have d := det_ne_zero_lem_140 P.matrix_linear_le_lem_378.1
  have r' := matrix_linear_eq_lem_4156 w.two w.neg w.norm_le_lem_972 w.IsMvpolyPolyCardExistsPred10
  have top := MatrixLinearNs1132.top P pt cm
  obtain ⟨sf, matrix_linear_iff_lem_120⟩ : _ ∧ MatrixLinearNs100 (L := G D.L) A P.e P.f := MatrixLinearNs1132.matrix_linear_iff_lem_120 P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ', h_step_hyp_29606, val', z'⟩ := matrix_linear_iff_lem_120.matrix_eq_zero_of_det_lem d w.two ne r' matrix_sum_mem_lem_4 top
  have coreArithmeticDef_1180 : ∀ i, zmodDef_102 A ϖ s col (Pi.single i 1) = MatrixLinearNs2500 s i := fun i => Matrix.ext w.matrix_linear_eq_lem_1642
  have sk := mvpolyPolySumDef_28 (matrixLinearDef_1048 D.L) artin_galois_eq_lem_4852 det_ne_zero_lem_100 (fun i => (P.mem i).2.2) top h_step_hyp_29606 val' z' sf
  have tensorKronecker := fun x => card_eq_lem_12 (x := x) top h_step_hyp_29606 val' matrix_linear_iff_lem_120 r' d w.two ne fun i => coreArithmeticDef_1180 i ▸ w.matrix_linear_ne_zero_lem_226 i
  have dq := fun σ : LinearRecurrenceNs94 => prod_eq_lem_8 (L := G D.L) (x := σ.symm ∘ mvpoly_poly_eq_lem_10 J) h_step_hyp_29606 val' z' matrix_linear_iff_lem_120 d (matrix_eq_lem_2804 w.two w.norm_le_lem_972 w.IsMvpolyPolyCardExistsPred10) (γ := σ.symm I) (μ := P.μ σ)
    fun i => ⟨(matrix_linear_eq_lem_3330 (P.matrix_linear_eq_lem_5466 σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (matrix_linear_eq_lem_3330 (MatrixLinearNs1132.coreArithmeticDef_20 P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  have schemesCurvesDef_654 : ∀ σ : LinearRecurrenceNs94, CoreArithmeticNs226 E σ (.refl ℂ) ∨ ∀ i, ρ' (σ ∘ P.e i) = 0 ∧ ρ' (σ ∘ P.f i) = 0 := fun σ => (matrixLinearDef_580 σ).imp_right fun u i =>
    ⟨z' _ (u i), (smul_eq_zero.1 ((ρ'.map_smul _ _).symm.trans ((congrArg ρ' (MatrixLinearNs1132.polynomial_rings_eq_lem_2330 P cm σ i).symm).trans (z' _ (matrix_linear_mem_lem_2122 (matrixLinearDef_1048 D.L) artin_galois_eq_lem_4852
      det_ne_zero_lem_100 (fun i => (P.mem i).2.2) sf (u i)))))).resolve_left ((MatrixLinearNs1132.matrix_linear_iff_lem_120 P cm σ).1 i).1⟩
  have l := w.submodule_lt_lem (I := Finset.univ)
  have ran := all top ((complexAnalyticDef_6 A ϖ s col Finset.univ).comap ρ') fun x u => Submodule.mem_comap.2 (by rw [z' x u]; exact zero_mem _)
  obtain ⟨ρ, rfl⟩ : ∃ ρ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 s, ρ = ρ' := ⟨_, rfl⟩
  have lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x := h_step_hyp_29606
  have val : ∀ i, ρ (P.e i) = MatrixLinearNs2500 s i ∧ ρ (P.f i) = (MatrixLinearNs2500 s i)ᵀ := val'
  replace schemesCurvesDef_654 : ∀ σ : LinearRecurrenceNs94, _ ∨ ∀ i, ρ (σ ∘ P.e i) = 0 ∧ ρ (σ ∘ P.f i) = 0 := schemesCurvesDef_654
  replace dq : ∀ σ : LinearRecurrenceNs94, ∃ q : ℚ, ρ (σ.symm ∘ mvpoly_poly_eq_lem_10 J) = diagonal fun p : s => σ.symm I * (q - (p.1 ⬝ᵥ P.μ σ : ℤ)) := dq
  have m0 : ∀ i, ρ (P.e i) ∈ complexAnalyticDef_6 A ϖ s col Finset.univ ∧ ρ (P.f i) ∈ complexAnalyticDef_6 A ϖ s col Finset.univ := fun i => by
    rw [(val i).1, (val i).2, ← coreArithmeticDef_1180]; exact l.1.2 i (Finset.mem_univ i)
  have m1 : ∀ y x, ρ y ∈ complexAnalyticDef_6 A ϖ s col Finset.univ → ρ x ∈ complexAnalyticDef_6 A ϖ s col Finset.univ →
      ρ (ad D.L ℂ y *ᵥ x) ∈ complexAnalyticDef_6 A ϖ s col Finset.univ := fun y x u v => by rw [lie]; exact l.1.1 _ u _ v
  have core_arithmetic_eq_lem_15772 : ∀ i p q, MatrixLinearNs2500 s i p q ∈ E := fun i p q => by rw [MatrixLinearNs2500, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  let V : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ) := ⨅ (σ : LinearRecurrenceNs94) (_ : ¬ CoreArithmeticNs226 E σ (.refl ℂ)), (LinearMap.ker ρ).comap (LT.A.S σ)
  have hV : ∀ x, x ∈ V ↔ ∀ σ, CoreArithmeticNs226 E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0 := fun x => by
    simp only [V, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, or_iff_not_imp_left]; rfl
  refine ⟨ρ, ⟨⟨matrix_eq_zero_lem_168, cm, w.matrix_linear_le_lem_2338 w.con, fun p => ⟨prod_mem fun i _ => zpow_mem (inv_mem (neg_mem (MatrixLinearNs1132.IsSumEqPred54 P cm i))) _, ?_,
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (inv_ne_zero (neg_ne_zero.2 (sf i).1))⟩⟩, lie, matrix_linear_prop_of_matrix_lem_98 ρ lie (fun i =>
    ⟨(P.mem i).2.1, by rw [(val i).1]; exact core_arithmetic_eq_lem_15772 i, by rw [(val i).2]; exact fun p q => core_arithmetic_eq_lem_15772 i q p⟩) z' top, sk, fun x b => matrix_linear_eq_zero_lem_210 pt (ext_of_mulVec_single
    fun l => (MatrixLinearNs1132.gen P (LinearMap.ker (ad D.L ℂ x).mulVecLin) (fun x u y v => ?_) (fun σ i => ?_) _).trans (zero_mulVec _).symm),
    ran m0 fun i x u => ⟨(m1 _ x (m0 i).1 u :), (m1 _ x (m0 i).2 u :)⟩, fun X u => (mem_lowerBounds.1 l.2 (V.map ρ) ⟨?_, fun i _ => ⟨⟨_, (hV _).2 fun σ => (schemesCurvesDef_654 σ).imp_right fun y =>
    (y i).1, (val i).1.trans (coreArithmeticDef_1180 i).symm⟩, _, (hV _).2 fun σ => (schemesCurvesDef_654 σ).imp_right fun y => (y i).2, (val i).2.trans
    (congrArg _ (coreArithmeticDef_1180 i).symm)⟩⟩ u).imp fun x y =>
    ⟨y.2, (hV x).1 y.1⟩, fun σ x => ?_⟩, ⟨val, fun x u => z' x u⟩, fun σ => (dq σ).imp fun q e => by simp [mvpoly_poly_coeff_ne_zero_lem, e, matrix_linear_eq_lem_10352], fun i => ?_⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [Lie.matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_128, u, v, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad D.L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : IsPolynomialRingsEqPred490 D.n ℂ) := congrArg (fun w : IsPolynomialRingsEqPred490 D.n ℂ => σ ∘ w) (tensorKronecker _ (b σ.symm) i).1
    rwa [matrix_eq_lem_270, matrix_linear_eq_lem_6510, coreArithmeticDef_32] at this
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, (hV _).2 fun σ => ((hV y).1 v σ).imp_right fun u => by rw [matrix_eq_lem_270, lie, u]; simp, lie x y⟩
  · obtain ⟨q, e⟩ := dq σ
    ext p p'
    simp only [lie, e, matrix_linear_le_lem_12, Matrix.sub_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul]
    ring
  obtain ⟨p, p1, p2⟩ := w.tot_deg_le_lem_164 i
  refine ⟨∑ p : s, (wt A ϖ p i).natAbs ^ 2, Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨p, p1⟩, Finset.mem_univ _, by simp [p2]⟩,
    fun σ => ?_⟩
  have H : ρ (ad D.L ℂ (P.e i) *ᵥ P.f i) = diagonal fun p : s => (wt A ϖ p i : ℂ) := by
    rw [lie, (val i).1, (val i).2]; exact matrix_eq_lem_2804 w.two w.norm_le_lem_972 w.IsMvpolyPolyCardExistsPred10 i
  have h_step_hyp_43428 : LT.A.ArtinGaloisNs846 E (LT.A.B D.L (P.e i) (P.f i)) := .matrix_linear_le_of_matrix_lem_2 (fun k => ((P.mem i).2.1 k).1) fun k => ((P.mem i).2.1 k).2
  rw [mvpoly_poly_coeff_ne_zero_lem, ← map_mul, matrix_linear_eq_lem_13362]
  split_ifs with u
  · rw [← map_natCast σ, ← Int.cast_natCast]
    rcases u.symm.IsCoreArithmeticEqPred2 cm with y | y
    · rw [show σ.symm ∘ (ad D.L ℂ (P.e i) *ᵥ P.f i) = ad D.L ℂ (P.e i) *ᵥ P.f i from h_step_hyp_43428.congr y, H]; simp [pow_two]
    · rw [show σ.symm ∘ (ad D.L ℂ (P.e i) *ᵥ P.f i) = -(ad D.L ℂ (P.e i) *ᵥ P.f i) from
        (h_step_hyp_43428.conj y).trans ((LT.A.det_eq_lem_342 P).mvpolyPolyDef_12 i), map_neg, neg_mul_neg, H]
      simp [pow_two]
  · rw [matrix_eq_lem_270, lie, ((schemesCurvesDef_654 _).resolve_left u i).1]; simp
theorem polynomial_rings_eq_lem_1742 {r N₀ : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.MatrixLinearNs946 D.L J E A ⊤) {s : Finset (IsMvpolyPolyEqPred104 r)} (matrix_eq_zero_lem_168 : J ∈ D.X) (cm : Lie.CombinatoricsGraphNs366 E)
    (g₀ : PureShimuraBounds.PolynomialRingsNs712 𝔉) (ln : SumStruct4 𝔉) (sl : PureShimuraBounds.MatrixLinearNs1292.PolynomialRingsNs1906 N₀ D.L) (sp : PureShimuraBounds.MatrixLinearNs1292.IsMultiplicativeSpectrumPoint N₀ P) (ci : Fintype.card s ≤ N₀) {ρ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 s}
    (lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) (coeffDef_70 : (∀ i, ρ (P.e i) = MatrixLinearNs2500 s i ∧ ρ (P.f i) = (MatrixLinearNs2500 s i)ᵀ) ∧
      ∀ x, (∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0) → ρ x = 0) (k) : PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798 (𝔉^[7] N₀) (ρ (Pi.single k 1)) := by
  have l := PureShimuraBounds.MatrixLinearNs1292.up g₀ N₀ 0 2
  have B := artin_galois_le_lem_900 g₀ sl.1 2
  have e : ∀ i, PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798 (𝔉^[2] N₀) (MatrixLinearNs2500 s i) := fun i p q => by
    rw [MatrixLinearNs2500, of_apply]; split_ifs; exacts [mvpoly_poly_iff_lem_86 B, polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 B)]
  refine rho g₀ ln (ci.trans l) (sl.mono l) lie (fun W u => ?_) k
  have u1 := fun i => u _ ((sp.2 i).1.mono l) ((coeffDef_70.1 i).1.symm ▸ e i)
  have core_arithmetic_eq_lem_20322 := fun i => u _ ((sp.2 i).2.mono l) (by rw [(coeffDef_70.1 i).2]; exact fun p q => e i q p)
  have v : ∀ x : IsPolynomialRingsEqPred490 D.n ℂ, (of fun (i : (Fin r ⊕ Fin r) × Fin D.n) j => ad D.L ℂ (i.1.elim P.e P.f) i.2 j) *ᵥ x = 0 ↔
      ∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0 := fun x => by
    have a : ∀ y, ad D.L ℂ x *ᵥ y = 0 ↔ ad D.L ℂ y *ᵥ x = 0 := fun y => by rw [matrix_eq_lem_1910, neg_eq_zero]
    simp only [a]
    exact ⟨fun h i => ⟨funext fun j => congrFun h (.inl i, j), funext fun j => congrFun h (.inr i, j)⟩, fun h => funext fun ⟨i, j⟩ => by
      cases i; exacts [congrFun (h _).1 j, congrFun (h _).2 j]⟩
  have z : ∀ x : IsPolynomialRingsEqPred490 D.n ℂ, (∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0) → x ∈ W := fun x y => Submodule.span_le.2
    (fun y p => (u y p.2.1 (by rw [coeffDef_70.2 y ((v y).1 p.1)]; exact fun _ _ => polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 B))).1)
    (((ln _ _ _ _ 0 ⊤ (abs_lt_lem_418 g₀ sl.1) ((Fintype.card_fin _).trans_le (sl.2.1.trans (witt_subspace_le_of_fin_place_ideal_lem_2 g₀ N₀))) (fun ⟨i, j⟩ k => by
      cases i; exacts [matrix_eq_lem_2300 g₀ sl (sp.2 _).1 j k, matrix_eq_lem_2300 g₀ sl (sp.2 _).2 j k]) fun _ => polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 (abs_lt_lem_418 g₀ sl.1))).1 fun _ =>
      ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).1 x ((v x).2 y))
  exact all (L := G D.L) (MatrixLinearNs1132.top P (connectedComponentIn_subset _ _ matrix_eq_zero_lem_168) cm) W z (fun i => ⟨(u1 i).1, (core_arithmetic_eq_lem_20322 i).1⟩)
    fun i x y => ⟨(u1 i).2 x y, (core_arithmetic_eq_lem_20322 i).2 x y⟩
theorem artin_galois_mem_lem_788 (hg : ArtinGaloisNs3068 𝔉 𝔊) (ln : SumStruct4 𝔉) (matrix_linear_eq_lem_7804 : IsSubmoduleIffPred48 𝔉) (core_arithmetic_eq_lem_13896 : ArtinGaloisNs2522 𝔉) (fs : IsMatrixCardExistsPred2) (lv : CanonicalHeights) : PureShimuraBounds.MatrixLinearNs1292.IsMatrixLinearExistsPred108 𝔊 :=
    fun D N₀ J E r A P ϖ s col n sd sp artin_galois_le_lem_820 lw h_step_hyp_33076 matrix_eq_zero_lem_168 cm matrixLinearDef_580 w hn => by
  classical
  have pt : J ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ matrix_eq_zero_lem_168
  have := cm.1
  have cr : ∀ (σ : LinearRecurrenceNs94) i, (((-(σ (P.c i)).re)⁻¹ : ℝ) : ℂ) = (-σ (P.c i))⁻¹ := fun σ i => by
    rw [ofReal_inv, ofReal_neg, conj_eq_iff_re.1 ((MatrixLinearNs1132.matrix_linear_iff_lem_120 P cm σ).1 i).2.1]
  obtain ⟨ρ, R, coeffDef_70, dq, artin_galois_eq_lem_1714⟩ := artin_galois_lt_of_matrix_prod_lem P matrix_eq_zero_lem_168 cm matrixLinearDef_580 w
  choose q dq using dq
  have g₀ := hg.1
  have B := artin_galois_le_lem_900 g₀ sd.1
  have l := fun k => PureShimuraBounds.MatrixLinearNs1292.up g₀ N₀ 0 k k.zero_le
  have ci : Fintype.card s ≤ N₀ := (Fintype.card_coe s).trans_le artin_galois_le_lem_820
  obtain ⟨-, -, ⟨K, det_le_lem_16, matrixLinearDef_800, coreArithmeticDef_352⟩, -, linear_recurrence_eq_lem_372⟩ := matrix_linear_eq_lem_7804 N₀ E sd.1 sp.1
  obtain ⟨m, lm, β, γ, f, sβ⟩ : ∃ m ≤ 𝔉^[2] N₀, ∃ β : Matrix s (Fin m) ℂ, ∃ γ, LT.M.MatrixLinearNs718 β γ K ∧ PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798 (𝔉^[1] N₀) β :=
    let ⟨β, γ, f, u, _⟩ := fs _ E K s (B 1) matrixLinearDef_800 coreArithmeticDef_352
    ⟨_, (Fintype.card_prod _ _).trans_le (mvpoly_poly_matrix_eq_zero_lem_2 g₀ (B 1) (ci.trans (l 1)) ((Fintype.card_fin _).trans_le det_le_lem_16)), β, γ, f, u⟩
  have st := fun a => LT.A.submodule_mem_lem_62 cm (a := a)
  obtain ⟨α, a1, sα, a2, a3⟩ := (linear_recurrence_eq_lem_372 cm).2.1
  obtain ⟨F, _, hF⟩ := matrix_linear_iff_lem_442 E
  obtain ⟨K'⟩ := matrix_sum_eq_lem_130 F
  have re : ∀ σ : LinearRecurrenceNs94, ∀ x ∈ F, (σ x).im = 0 := fun σ x u =>
    conj_eq_iff_im.1 ((cm.2.2 σ x ((hF x).1 u).1).2.symm.trans (congrArg _ ((hF x).1 u).2))
  obtain ⟨x, x1, matrixLinearDef_1608, core_arithmetic_le_lem_5742⟩ := (matrix_linear_eq_lem_7804 _ F (B 1) ((linear_recurrence_eq_lem_372 cm).1 F hF)).2.2.2.1 K' (fun t => -(K'.s t α).im * (-1) ^ n (K'.s t)) (fun t => re _)
    fun t => mul_ne_zero
    (neg_ne_zero.2 fun u => cm.2.1.elim fun b y => y.2 (conj_eq_iff_im.1 ((K'.s t).injective ((cm.2.2 _ b y.1).2.trans
      (a3 (IsPolynomialRingsExistsPred102 _) _ (conj_eq_iff_im.2 u) b y.1))))) (zpow_ne_zero _ (by norm_num))
  have h_step_hyp_17430 := (hF x).1 x1
  have hE := fun p => (R.mem.2.2.2 p).1
  obtain ⟨ψ, hψ⟩ := K.matrix_sum_eq_lem_140 (artin_galois_mem_of_matrix_lem_12 (artin_galois_mem_of_matrix_lem_12 (M := βᴴ) (fun p q => st _ (f.coreArithmeticDef_2492 q p)) (N := diagonal ((α * x) • fun p : s =>
    ∏ i, (-P.c i)⁻¹ ^ p.1 i)) fun p q => by
      rw [diagonal_apply]; split_ifs; exacts [mul_mem (mul_mem a1 h_step_hyp_17430.1) (hE p), zero_mem _]) f.coreArithmeticDef_2492)
  obtain ⟨a, ha⟩ := f.matrix_eq_lem_686 (X := α • 1) fun p q => mul_mem a1 (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _])
  choose ϱ h_lt_hyp_82 using fun k => f.matrix_eq_lem_686 (R.artinGaloisDef_934 k)
  have submoduleMatrixMatrixDef_2 := matrix_linear_eq_lem_6880 h_lt_hyp_82
  have d0 : ∀ σ, I * (2 * n σ + 1 - 2 * q σ : ℝ) = I * (2 * n σ + 1) - 2 * mvpoly_poly_coeff_ne_zero_lem ρ σ (mvpoly_poly_eq_lem_10 J) ⟨0, w.z.1⟩ ⟨0, w.z.1⟩ := fun σ => by
    rw [dq]; simp; ring
  obtain ⟨z, matrixLinearDef_906⟩ := f.matrix_prop_lem_22 (X := fun σ => (I * (2 * n σ + 1 - 2 * q σ : ℝ)) • 1) (fun σ τ e => by
    rw [d0, d0, (hn τ σ).1 e, f.core_arithmetic_eq_lem_17920 (submoduleMatrixMatrixDef_2 _) σ, f.core_arithmetic_eq_lem_17920 (submoduleMatrixMatrixDef_2 _) τ, matrix_mem_lem_226 f.coreArithmeticDef_2492 e, matrix_mem_lem_226 f.coreArithmeticDef_2634 e]) fun σ => by
    rw [d0, d0, (hn σ (IsPolynomialRingsExistsPred102 σ)).2 fun _ _ => rfl, f.log_le_lem (show Q β (fun σ => mvpoly_poly_coeff_ne_zero_lem ρ σ (mvpoly_poly_eq_lem_10 J)) (matrixMatrixDef_14 (∑ k, J k • artin_galois_iff_lem_86 (ϱ k))) by
      rw [tensor_liouville_eq_of_sum_lem_2]; exact submoduleMatrixMatrixDef_2 _) σ, matrix_eq_lem_1158]
    simp only [map_apply, star_sub, star_mul', star_add, star_star, star_ofNat, star_intCast, star_one,
      show star I = -I from conj_I]
    congr 1; push_cast; ring
  have h_norm_le_hyp_56 : ∀ i, (((-(P.c i).re)⁻¹ : ℝ) : ℂ) ∈ E := fun i => Set.mem_of_eq_of_mem (cr (.refl ℂ) i) (inv_mem (neg_mem (MatrixLinearNs1132.IsSumEqPred54 P cm i)))
  obtain ⟨primeDef_224, sc, -, h_sum_hyp_170⟩ := core_arithmetic_eq_lem_13896 D N₀ J E r A ⊤ P (artin_galois_iff_lem_370.1 sd).1 matrix_eq_zero_lem_168 cm sp
  replace h_sum_hyp_170 := h_sum_hyp_170 matrix_linear_mem_lem_2534
  have h_eq_hyp_4360 := polynomial_rings_eq_lem_1742 P matrix_eq_zero_lem_168 cm g₀ ln (artin_galois_iff_lem_370.1 sd).1 sp ci R.lie coeffDef_70
  have sh : PureShimuraBounds.MatrixLinearNs1292.LinearRecurrenceNs128 (𝔉^[4] N₀) fun p : s => ∏ i, (-P.c i)⁻¹ ^ p.1 i := fun p => sum_prod_le_lem_38 (F := 𝔉) g₀ (B 3)
    ((Finset.card_fin r).trans_le ((primeDef_224.trans sd.2.1.1).trans (l 3))) fun i _ =>
      artin_galois_eq_of_abs_lem (F := 𝔉) g₀ (B 2) (poly_coeff_nat_deg_ne_zero_lem (sum_le_lem_114 (F := 𝔉) g₀ (B 1) (sc i))) ((lw _ p.2 i).trans (Int.ofNat_le.2 (l 2)))
  have h_step_hyp_9598 : PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798 (𝔉^[8] N₀) (ψ.map (Rat.cast : ℚ → ℂ)) := by
    rw [hψ]
    exact matrix_card_sum_le_lem (F := 𝔉) g₀ (B 7) ((Finset.card_fin _).trans_le (det_le_lem_16.trans (PureShimuraBounds.MatrixLinearNs1292.up g₀ N₀ 1 7))) fun t _ => matrix_linear_eq_lem_1756 _ (coeff_exists_lem_14 (F := 𝔉) g₀ (B 6) (ci.trans (l 6))
      (coeff_exists_lem_14 (F := 𝔉) g₀ (B 5) (ci.trans (l 5)) (fun i j => polynomial_rings_le_lem_1476 (coeff_ne_zero_lem_18 (starRingEnd ℂ) (sβ j i)) (PureShimuraBounds.MatrixLinearNs1292.up g₀ N₀ 1 5)) (artin_galois_eq_lem_7556 (B 5) fun p =>
        artin_galois_eq_lem_796 (F := 𝔉) g₀ (B 4) (polynomial_rings_le_lem_1476 (artin_galois_eq_lem_796 (F := 𝔉) g₀ (B 2) (polynomial_rings_le_lem_1476 sα (PureShimuraBounds.MatrixLinearNs1292.up g₀ N₀ 1 2)) matrixLinearDef_1608) (PureShimuraBounds.MatrixLinearNs1292.up g₀ N₀ 3 4)) (sh p))) (sβ.mono (PureShimuraBounds.MatrixLinearNs1292.up g₀ N₀ 1 6)))
  have polynomialRingsDef_692 := matrix_linear_prop_of_card_lem g₀ (B 2) ln (ci.trans (l 2)) f lm (sβ.mono (PureShimuraBounds.MatrixLinearNs1292.up g₀ N₀ 1 2)) (X := α • 1) (by
    rw [smul_one_eq_diagonal]; exact artin_galois_eq_lem_7556 (B 2) fun _ => polynomial_rings_le_lem_1476 sα (PureShimuraBounds.MatrixLinearNs1292.up g₀ N₀ 1 2)) ha
  have sz := matrixMatrixDef_222 g₀ (B 10) ln (ci.trans (l 10)) f (lm.trans (PureShimuraBounds.MatrixLinearNs1292.up g₀ N₀ 2 10)) (sβ.mono (PureShimuraBounds.MatrixLinearNs1292.up g₀ N₀ 1 10)) matrixLinearDef_906 fun σ => by
    have u : |2 * n σ + 1| ≤ (𝔉^[8] N₀ : ℕ) := by
      have := (mvpoly_poly_matrix_eq_zero_lem_2 g₀ sd.1 (polynomial_rings_eq_lem_4406 sd.1 (k := 3)) le_rfl).trans (PureShimuraBounds.MatrixLinearNs1292.up g₀ N₀ 1 8)
      have := polynomial_rings_eq_lem_4406 sd.1 (k := 1)
      have := abs_le.1 (h_step_hyp_33076 σ)
      exact abs_le.2 ⟨by omega, by omega⟩
    have u1 := polynomial_rings_le_of_abs_lem_8 (K := ℂ) u (polynomial_rings_eq_lem_4406 (B 8))
    have core_arithmetic_eq_lem_20322 := polynomial_rings_le_of_abs_lem_8 (K := ℂ) (c := 2) (Int.ofNat_le.2 (polynomial_rings_eq_lem_4406 (B 8) (k := 2))) (polynomial_rings_eq_lem_4406 (B 8))
    push_cast at u1 core_arithmetic_eq_lem_20322
    rw [d0, smul_one_eq_diagonal, sum_eq_lem_2266, Matrix.sum_apply]
    exact artin_galois_eq_lem_7556 (B 10) fun _ => artin_galois_eq_lem_6822 (F := 𝔉) g₀ (B 9) (artin_galois_eq_lem_796 (F := 𝔉) g₀ (B 8) (nat_deg_le_lem_164 (B 8)) u1) (artin_galois_eq_lem_796 (F := 𝔉) g₀ (B 8) core_arithmetic_eq_lem_20322 (sum_mem_lem_512 (F := 𝔉) g₀ (B 7)
      ((Finset.card_fin _).trans_le (sd.2.1.1.trans (l 7))) (fun k => polynomial_rings_le_lem_1476 (coeff_ne_zero_lem_18 ofRealHom (h_sum_hyp_170 k)) (PureShimuraBounds.MatrixLinearNs1292.up g₀ N₀ 1 7)) fun k => matrix_linear_eq_lem_1756 σ (h_eq_hyp_4360 k) _ _))
  refine ⟨fun i => (-(P.c i).re)⁻¹, fun i => ⟨h_norm_le_hyp_56 i, MatrixLinearNs1132.sumDef_8 P pt cm (.refl ℂ) i⟩, ρ, m, lm.trans (hg.mvpoly_poly_tot_deg_ne_zero_lem N₀ 2), β, ϱ, ψ, a, z, ?_⟩
  simp only [show ∀ i, (((-(P.c i).re)⁻¹ : ℝ) : ℂ) = (-P.c i)⁻¹ from cr (.refl ℂ)]
  refine ⟨?_, ⟨artin_galois_eq_lem_10188 (hg.mvpoly_poly_tot_deg_ne_zero_lem N₀ 0) sd, h_sum_hyp_170.mono (hg.mvpoly_poly_tot_deg_ne_zero_lem N₀ 1), sp.1.mono (hg.mvpoly_poly_tot_deg_ne_zero_lem N₀ 0), ci.trans (hg.mvpoly_poly_tot_deg_ne_zero_lem N₀ 0), fun k => (h_eq_hyp_4360 k).mono (hg.mvpoly_poly_tot_deg_ne_zero_lem N₀ 7)⟩,
    sh.mono (hg.mvpoly_poly_tot_deg_ne_zero_lem N₀ 4), sβ.mono (hg.mvpoly_poly_tot_deg_ne_zero_lem N₀ 1), fun i j => polynomial_rings_le_lem_1476 (polynomial_rings_eq_of_coeff_lem_18 (Rat.castHom ℂ) Rat.cast_injective (h_step_hyp_9598 i j)) (hg.mvpoly_poly_tot_deg_ne_zero_lem N₀ 8),
    PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798.mono (hg.mvpoly_poly_tot_deg_ne_zero_lem N₀ 4) polynomialRingsDef_692, fun i j => polynomial_rings_le_lem_1476 (polynomial_rings_eq_of_coeff_lem_18 ofRealHom ofReal_injective (sz i j)) (hg.mvpoly_poly_tot_deg_ne_zero_lem N₀ 12)⟩
  clear sz polynomialRingsDef_692 h_step_hyp_9598 sh h_eq_hyp_4360 h_sum_hyp_170 sc primeDef_224 matrixLinearDef_1608 sα sβ lm linear_recurrence_eq_lem_372 matrixLinearDef_800 coreArithmeticDef_352 det_le_lem_16 ci l B g₀ h_step_hyp_33076 lw artin_galois_le_lem_820 sp sd
  refine ⟨⟨R, (lv r A ϖ s col E 1 0 w (by simp [one_mem]) (by simp)).2.1⟩, ⟨K, γ, α, α * x, f.coreArithmeticDef_2492, f.coreArithmeticDef_2634, f.abs_lt_lem_418, f.gb, hψ, ha, a1,
    mul_mem a1 h_step_hyp_17430.1, a2, by rw [star_mul', a2, h_step_hyp_17430.2, neg_mul], a3, fun σ p => ?_⟩, h_lt_hyp_82, fun σ => ⟨⟨_, (matrixLinearDef_906 σ).trans (by
      rw [Matrix.smul_mul, Matrix.one_mul])⟩, ?_⟩, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ p.1 i := Finset.prod_pos fun i _ => zpow_pos (MatrixLinearNs1132.sumDef_8 P pt cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ p.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ p.1 i : ℝ) := by
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, ofReal_prod, ofReal_zpow, cr]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, LT.M.abs_sum_prod_mem_lem, mul_comm (P.μ σ _)] at u
    obtain ⟨t, e⟩ := K'.polynomial_rings_iff_lem_290 σ
    have y : 0 < -(σ α).im * (-1) ^ n σ * (σ x).re := by
      rw [e x x1]
      rcases CoreArithmeticNs226.IsCoreArithmeticEqPred2 (σ := K'.s t) (ρ := σ) cm fun b u v => (e b ((hF b).2 ⟨u, v⟩)).symm with y | y
      · rw [y α a1, (hn _ _).1 y]; exact core_arithmetic_le_lem_5742 t
      · rw [y α a1, (hn _ _).2 y, zpow_sub_one₀ (by norm_num), _root_.zpow_neg, ← _root_.inv_zpow]
        simpa using core_arithmetic_le_lem_5742 t
    rw [map_mul, map_mul, v, zpow_add₀ (by norm_num), ← mul_assoc I, re_mul_ofReal]
    refine (mul_pos y u).trans_eq ?_
    simp only [dotProduct, mul_re, mul_im, I_re, I_im, re σ x x1]
    ring
  · refine Q.congr (c := matrixMatrixDef_14 (matrixDetDef_42 ϱ z J)) (X' := fun σ => I • matrix_linear_le_lem_12 fun p : s => 2 * n σ + 1 - 2 * (p.1 ⬝ᵥ P.μ σ))
      (by rw [matrixDetDef_42, two_smul, map_add, map_add, tensor_liouville_eq_of_sum_lem_2]; exact ((submoduleMatrixMatrixDef_2 _).add (submoduleMatrixMatrixDef_2 _)).add matrixLinearDef_906)
      (fun σ => ?_) σ
    rw [dq, matrix_linear_le_lem_12, ← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add, diagonal_add]
    congr; funext p; simp; ring
  obtain ⟨N, MatrixLinearNs996, hN⟩ := artin_galois_eq_lem_1714 ⟨0, P.matrix_linear_le_lem_378.2⟩
  have t := (MatrixLinearNs1132.matrix_linear_iff_lem_120 P cm (.refl ℂ)).2.combinatorics_graph_exists_lem_2 w.two (fun i => (P.mem i).1) ⟨0, P.matrix_linear_le_lem_378.2⟩
  obtain ⟨N', e⟩ := LT.A.artin_galois_iff_lem_526 (L := D.L) (e := P.e ⟨0, P.matrix_linear_le_lem_378.2⟩) (f := P.f ⟨0, P.matrix_linear_le_lem_378.2⟩) rfl
    (t.lie_h_e_smul ℂ) ((t.lie_lie_smul_f ℂ).trans (neg_smul _ _).symm) t.e_ne_zero
  obtain ⟨t₀, u₀⟩ := K.polynomial_rings_iff_lem_290 (.refl ℂ)
  obtain ⟨T, hT⟩ : ∃ T : CoreArithmeticNs1920 D.n ℚ, ∀ x y, (matrix_linear_eq_lem_5424 ϱ x * matrix_linear_eq_lem_5424 ϱ y).trace = x ⬝ᵥ polynomial_rings_eq_of_matrix_lem_166 T *ᵥ y := ⟨of fun i j => (ϱ i * ϱ j).trace, fun x y => by
    simp only [matrix_linear_eq_lem_5424, Finset.sum_mul_sum, trace_sum, dotProduct, mulVec, Finset.mul_sum _ _ (x _)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, trace_smul, ← matrix_eq_lem_2202, smul_eq_mul,
      show (polynomial_rings_eq_of_matrix_lem_166 (ϱ i * ϱ j)).trace = polynomial_rings_eq_of_matrix_lem_166 (of fun i j => (ϱ i * ϱ j).trace) i j from (Rat.cast_sum _ _).symm]
    ring⟩
  let M : ℕ := ∑ t, if CoreArithmeticNs226 E (K.s t).symm (.refl ℂ) then N else 0
  have M0 : 0 < M := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨t₀, Finset.mem_univ _, by
    rwa [if_pos (show CoreArithmeticNs226 E (K.s t₀).symm (.refl ℂ) from fun b u _ => (K.s t₀).symm_apply_eq.2 (u₀ b u))]⟩
  have b : ∀ x y, toBilin' (polynomial_rings_eq_of_matrix_lem_166 (T - (M / (N' + 4 : ℕ) : ℚ) • matrix_linear_mem_lem_2370 D.L ℚ)) x y =
      (matrix_linear_eq_lem_5424 ϱ x * matrix_linear_eq_lem_5424 ϱ y).trace - (M / (N' + 4 : ℕ) : ℚ) * (x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ y) := fun x y => by
    rw [toBilin'_apply', hT, matrix_eq_zero_lem_162, sub_mulVec, dotProduct_sub, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec]
    congr; ext; simp [polynomial_rings_eq_of_matrix_lem_166, matrix_linear_mem_lem_2370]
  have li := fun x y => f.ext (submoduleMatrixMatrixDef_2 _) (((submoduleMatrixMatrixDef_2 x).mul (submoduleMatrixMatrixDef_2 y)).core_arithmetic_prop_lem_12 ((submoduleMatrixMatrixDef_2 y).mul (submoduleMatrixMatrixDef_2 x))) fun σ => matrix_eq_zero_lem_92 R σ x y
  refine ⟨M / (N' + 4 : ℕ), by positivity, fun x => sub_eq_zero.1 ((b x x).symm.trans (LinearMap.congr_fun (LT.A.polynomial_rings_eq_lem_86 (L := D.L)
    (fun x u v => ?_) P (fun x y => by rw [b, b, trace_mul_comm, matrix_linear_eq_lem_2948]) (fun σ x u => LinearMap.ext fun y => ?_)
    (o := ⟨0, P.matrix_linear_le_lem_378.2⟩) ?_ x) x))⟩
  · rw [b, b, LT.A.artin_galois_eq_lem_5694, LT.A.artin_galois_eq_lem_5694, li, li, matrix_eq_lem_1636, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm,
      mul_assoc, mul_assoc]
    ring
  · have := congrArg σ (LinearMap.congr_fun u (σ.symm ∘ y))
    rw [toBilin'_apply', ← matrix_eq_lem_1194] at this
    rw [toBilin'_apply']
    simpa only [dotProduct, map_sum, map_mul, Function.comp_apply, RingEquiv.apply_symm_apply, LinearMap.zero_apply,
      map_zero] using! this
  · rw [b, e, LT.A.artin_galois_eq_lem_5694, f.trace ((submoduleMatrixMatrixDef_2 _).mul (submoduleMatrixMatrixDef_2 _)), Finset.sum_congr rfl fun t _ => hN (K.s t), Rat.cast_div,
      Rat.cast_natCast, Rat.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    simp [M]
end PureShimura.MatrixLinearNs1342.S
