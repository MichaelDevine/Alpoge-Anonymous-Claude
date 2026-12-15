module
public import Proofs.WittSubspace.WittSubspaceNs1084MvpolyPoly1186

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs1084
open AbcStatement NumberField Height Real Module

def abelianHeightsDef_702 {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {A : Subalgebra ℚ K}
    (φ : A →ₐ[ℚ] F) : CoreArithmeticNs62 K F where
  A := A.toSubring
  φ :=
    { toFun := fun y => φ ⟨y.1, y.2⟩
      map_one' := by first | exact map_one φ | (convert map_one φ using 2)
      map_mul' := fun y y' => by first | exact map_mul φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ | (convert map_mul φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ using 2)
      map_zero' := by first | exact map_zero φ | (convert map_zero φ using 2)
      map_add' := fun y y' => by first | exact map_add φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ | (convert map_add φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ using 2) }

theorem abelian_heights_eq_lem_2478 {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {A : Subalgebra ℚ K}
    (φ : A →ₐ[ℚ] F) {y : K} (hy : y ∈ A) : (abelianHeightsDef_702 φ).val y = φ ⟨y, hy⟩ := by
  unfold CoreArithmeticNs62.val
  split_ifs with h
  · rfl
  · exact absurd hy h

theorem abelian_heights_eq_lem_1038 : IsWittSubspaceEqPred812 := by
  intro hcover hbounds h_eq_hyp_4528 h_card_hyp_132 𝒟 err frame P m k N f hf core_arithmetic_eq_zero_lem_46 ε hε
  classical
  obtain ⟨polynomial_rings_iff_lem_290⟩ := hcover P m k N f hf
  obtain ⟨n, R, u, G, hR, hu, matrix_eq_zero_lem_168, hb⟩ := hbounds P m k N f core_arithmetic_eq_zero_lem_46 polynomial_rings_iff_lem_290
  have hε' : 0 < ε / (m + 1) := by positivity
  obtain ⟨G', hG'⟩ := frame P (Fin n) u hu matrix_eq_zero_lem_168 (ε / (m + 1)) hε'
  let t : Finset P.K := Finset.univ.image P.x ∪ Finset.univ.image f ∪ G ∪ G'
  let U : P.PolynomialRingsNs1768 f :=
    { A := Algebra.adjoin ℚ (t : Set P.K)
      fg := ⟨t, rfl⟩
      matrix_linear_mem_lem_1556 := fun i => Algebra.subset_adjoin (by simp [t])
      artin_galois_mem_lem_482 := fun i => Algebra.subset_adjoin (by simp [t]) }
  refine ⟨U, fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := hG' d hd
  refine ⟨C, (m + 2) * Real.log R, ?_⟩
  intro F _ _ hF φ
  let z : CoreArithmeticNs62 P.K F := abelianHeightsDef_702 φ
  have zmodDef_48 : ∀ (y : P.K) (hy : y ∈ U.A), z.val y = φ ⟨y, hy⟩ := fun y hy => abelian_heights_eq_lem_2478 φ hy
  have h_mem_hyp_1534 : ∀ y ∈ t, y ∈ z.A := fun y hy =>
    (Algebra.subset_adjoin (Finset.mem_coe.2 hy) : y ∈ Algebra.adjoin ℚ (t : Set P.K))
  have hG : ∀ g ∈ G, g ∈ z.A := fun g hg => h_mem_hyp_1534 g (by simp [t, hg])
  have h_mem_hyp_396 : ∀ g ∈ G', g ∈ z.A := fun g hg => h_mem_hyp_1534 g (by simp [t, hg])
  have hQ : ∀ q : ℚ, (q : P.K) ∈ z.A := fun q => by
    first
      | exact (U.A.algebraMap_mem q : _)
      | simpa using U.A.algebraMap_mem q
      | exact (by simpa [h_step_hyp_34372] using U.A.algebraMap_mem q : (q : P.K) ∈ U.A)
  obtain ⟨hy0, h_card_hyp_38, h_eq_hyp_7570, hg, IsArtinGaloisLePred110, h_fin_place_finite_hyp_6, hloc⟩ := hb F z hG
  have hfin := (h_card_hyp_132 P F (fun b => z.val (P.x b))).2.2 hg
  have matrix_linear_mem_lem_1702 := (h_card_hyp_132 P F (fun b => z.val (P.x b))).1
  have hx0 : (fun b => z.val (P.x b)) ≠ 0 := by
    intro h
    have h0 : z.val (P.x 0) = 0 := congrFun h 0
    have h1 : (⟨P.x 0, U.matrix_linear_mem_lem_1556 0⟩ : U.A) = 1 := Subtype.ext P.x_zero
    rw [zmodDef_48 _ (U.matrix_linear_mem_lem_1556 0), h1, map_one] at h0
    exact one_ne_zero h0
  have hsum := h_eq_hyp_4528 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i))
    (fun b => z.val (P.x b)) (fun a => z.val (P.matrixDetDef_90 (u a))) (fun a i => z.val (u a i))
    (IsInfPlaceFinPlaceFinPlaceExistsPred P fun b => z.val (P.x b)) IsArtinGaloisLePred110 h_fin_place_finite_hyp_6 hR hy0 hx0 h_card_hyp_38 h_eq_hyp_7570 hfin hloc
  have hframe : ∀ l : Fin m, infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β))) (fun β i => z.val (u β i))
      (IsArtinGaloisLePred110 l) (h_fin_place_finite_hyp_6 l) ≤ ε / (m + 1) * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|) :=
    fun l => hC F hF z h_mem_hyp_396 hQ (IsArtinGaloisLePred110 l) (h_fin_place_finite_hyp_6 l)
  have hS : ∑ l : Fin m, infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β))) (fun β i => z.val (u β i))
      (IsArtinGaloisLePred110 l) (h_fin_place_finite_hyp_6 l) ≤ m * (ε / (m + 1) * logHeight (fun i => z.val (P.x i)) +
        err C (Real.log |(discr F : ℝ)|)) := by
    calc _ ≤ ∑ _l : Fin m, (ε / (m + 1) * logHeight (fun i => z.val (P.x i)) +
          err C (Real.log |(discr F : ℝ)|)) := Finset.sum_le_sum fun l _ => hframe l
      _ = _ := by
        first
          | rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          | simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
          | (simp; ring)
  have hH : 0 ≤ logHeight (fun i => z.val (P.x i)) := by
    first
      | exact logHeight_nonneg _
      | exact Real.log_nonneg (one_le_mulHeight _)
      | (unfold logHeight; positivity)
  have hm : (m : ℝ) * (ε / (m + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h_log_height_le_hyp_20 : (m : ℝ) * (ε / (m + 1)) * logHeight (fun i => z.val (P.x i)) ≤
      ε * logHeight (fun i => z.val (P.x i)) := mul_le_mul_of_nonneg_right hm hH
  have hD : (0 : ℝ) < d := by
    rw [← hF]
    first
      | exact_mod_cast Module.finrank_pos
      | exact_mod_cast FiniteDimensional.finrank_pos
  have core_arithmetic_exists_lem_828 : (d : ℝ) ≠ 0 := hD.ne'
  rw [hF] at matrix_linear_mem_lem_1702 hsum
  have mvpolyPolyMvpolyDef_202 : logHeight (fun i => φ ⟨f i, U.artin_galois_mem_lem_482 i⟩) = logHeight (fun i => z.val (f i)) := by
    congr 1; funext i; exact (zmodDef_48 _ _).symm
  have ex : logHeight (fun i => φ ⟨P.x i, U.matrix_linear_mem_lem_1556 i⟩) = logHeight (fun i => z.val (P.x i)) := by
    congr 1; funext i; exact (zmodDef_48 _ _).symm
  have measurableDef_2 : P.IsPrimeSpectrumIdealNormIdealLtPred4 (fun i => φ ⟨P.x i, U.matrix_linear_mem_lem_1556 i⟩) = P.IsPrimeSpectrumIdealNormIdealLtPred4 (fun i => z.val (P.x i)) := by
    congr 1; funext i; exact (zmodDef_48 _ _).symm
  show logHeight (fun i => φ ⟨f i, U.artin_galois_mem_lem_482 i⟩) / d ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 (fun i => φ ⟨P.x i, U.matrix_linear_mem_lem_1556 i⟩) +
    (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.matrix_linear_mem_lem_1556 i⟩) / d) +
      (m * (err C (Real.log |(discr F : ℝ)|) / d) + (m + 2) * Real.log R)
  rw [mvpolyPolyMvpolyDef_202, ex, measurableDef_2, matrix_linear_mem_lem_1702, div_le_iff₀ hD]
  calc _ ≤ (m : ℝ) * (∑ᶠ (w) (_ : IsInfPlaceFinPlaceFinPlaceExistsPred P (fun b => z.val (P.x b)) w), logNorm w) +
        (k + ε) * logHeight (fun i => z.val (P.x i)) + m * err C (Real.log |(discr F : ℝ)|) +
        (m + 2) * Real.log R * d := by linear_combination hsum + hS + h_log_height_le_hyp_20
    _ = _ := by
      first
        | (field_simp; ring)
        | field_simp
        | (rw [eq_comm]; field_simp; ring)

end Arithmetic2.V.WittSubspaceNs1084
