module

public import Proofs.Galois.GaloisNumberFieldDist10
public import Proofs.Galois.GaloisNumberFieldNnreal10
public import Proofs.Integration.IntegralLe
public import Proofs.Measure.MeasureIntegrableGalois2
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Galois.GaloisNumberFieldDist15
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Measure.MeasureIntegrableGaloisEq

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {p : aux_sym_360 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace AuxStruct10

theorem aux_sym_8686 (U : AuxStruct10 h p ℓ A ρ o) {γ : ℝ} (hγ : 2 * ρ * (U.e + 2 * U.θ) ≤ γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ aux_decl_482 h.toExt ℓ o → ∀ z : h.W.M.F, aux_sym_270 h.toExt ρ z →
      AuxNs2807 h.toExt {y} {z} → ∀ o' : ℝ, 0 ≤ o' → aux_sym_7723 h.toExt ρ o' z →
        aux_sym_6129 (U.s.auxDef_274.aux_sym_27 y) (U.s.auxDef_274.aux_sym_27 z) ≤ γ + ρ * o' := by
  intro y u h_step_241 z hz hap o' ho' h_step_47391
  simp only [aux_decl_482, Set.mem_setOf_eq] at h_step_241
  obtain ⟨-, -, i, g, h_step_33282, -⟩ := h_step_241
  obtain ⟨z', h_step_21565, h_step_50059⟩ := h_step_47391
  have hρ : 0 ≤ ρ := dist_nonneg.trans hz.2
  obtain ⟨k, I, J, h_step_35628, -, hA, hB⟩ := aux_lem_31689 h.toExt hap g⁻¹ U.I₀
  obtain ⟨h_step_1474, -⟩ := hA y rfl
  have h_step_49685 : AuxNs6681 J (k • z) := hB z rfl
  have hnr : ∀ w : h.W.M.F, aux_sym_2804 (U.s.auxDef_274.aux_sym_27 w) = aux_sym_2804 w := fun w => (U.s.auxDef_274.res.aux_eq_lem_3563 w).2
  have hip : ∀ a b : h.W.M.F,
      aux_sym_6129 (U.s.auxDef_274.aux_sym_27 (k • a)) (U.s.auxDef_274.aux_sym_27 (k • b)) = aux_sym_6129 (U.s.auxDef_274.aux_sym_27 a) (U.s.auxDef_274.aux_sym_27 b) := by
    intro a b
    have hn : ∀ w : h.W.M.F, aux_sym_2804 (U.s.auxDef_274.aux_sym_27 (k • w)) = aux_sym_2804 (U.s.auxDef_274.aux_sym_27 w) := fun w => by
      rw [hnr, hnr, aux_sym_10207.AuxNs2966.GaloisNumberFieldNs12.aux_lem_32242]
    unfold aux_sym_6129
    rw [hn, hn, U.s.auxDef_274.aux_lem_5077, U.s.auxDef_274.aux_lem_5077, _root_.dist_smul]
  have h_step_46621 : dist (k • y) (U.aux_sym_3989 i).1 ≤ U.θ := by
    rw [h_step_1474]
    have h1 : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← _root_.dist_smul g, smul_inv_smul]
    have h2 := (U.aux_sym_3679 i).1
    calc dist (g⁻¹ • y) (U.aux_sym_3989 i).1 ≤ dist (g⁻¹ • y) (ℓ i).1 + dist (ℓ i).1 (U.aux_sym_3989 i).1 :=
          dist_triangle _ _ _
      _ ≤ U.θ := by rw [h1, dist_comm (ℓ i).1]; linarith
  have hnz : aux_sym_2804 (k • z) ≤ ρ := by rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs12.aux_lem_32242]; exact hz.2
  have aux_sym_2577 : aux_sym_6129 (U.s.auxDef_274.aux_sym_27 (k • y)) (U.s.auxDef_274.aux_sym_27 (k • z)) ≤
      aux_sym_6129 (U.s.auxDef_274.aux_sym_27 (U.aux_sym_3989 i).1) (U.s.auxDef_274.aux_sym_27 (k • z)) + ρ * U.θ := by
    have h1 := aux_le_lem_3977 (U.s.auxDef_274.aux_sym_27 (k • z)) (U.s.auxDef_274.aux_sym_27 (k • y)) (U.s.auxDef_274.aux_sym_27 (U.aux_sym_3989 i).1)
    rw [aux_sym_876 (U.s.auxDef_274.aux_sym_27 (k • z)) (U.s.auxDef_274.aux_sym_27 (k • y)),
      aux_sym_876 (U.s.auxDef_274.aux_sym_27 (k • z)) (U.s.auxDef_274.aux_sym_27 (U.aux_sym_3989 i).1), hnr] at h1
    have hd := U.s.auxDef_274.res.dist_le_lem_162 (k • y) (U.aux_sym_3989 i).1
    have h3 : aux_sym_2804 (k • z) * dist (U.s.auxDef_274.aux_sym_27 (k • y)) (U.s.auxDef_274.aux_sym_27 (U.aux_sym_3989 i).1) ≤ ρ * U.θ :=
      mul_le_mul hnz (hd.trans h_step_46621) dist_nonneg hρ
    linarith [le_abs_self (aux_sym_6129 (U.s.auxDef_274.aux_sym_27 (k • y)) (U.s.auxDef_274.aux_sym_27 (k • z)) -
      aux_sym_6129 (U.s.auxDef_274.aux_sym_27 (U.aux_sym_3989 i).1) (U.s.auxDef_274.aux_sym_27 (k • z)))]
  have hR' : aux_sym_740 (k • z') ((ρ.toNNReal : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ hρ]
    exact aux_sym_9833.Field.MeasureIntegrableNs25.aux_lem_24246 h.toExt k h_step_21565
  have aux_sym_5488 : dist (k • z) ((k • z).aux_decl_133 ρ.toNNReal) ≤ o' :=
    calc dist (k • z) ((k • z).aux_decl_133 ρ.toNNReal) ≤ dist (k • z) (k • z') := dist_le_of_nnreal_lem_63 _ _ _ hR'
      _ = dist z z' := _root_.dist_smul k z z'
      _ ≤ o' := h_step_50059
  have aux_sym_8847 : aux_sym_6129 (U.s.auxDef_274.aux_sym_27 (U.aux_sym_3989 i).1) (U.s.auxDef_274.aux_sym_27 (k • z)) ≤
      aux_sym_6129 (U.s.auxDef_274.aux_sym_27 (U.aux_sym_3989 i).1) (U.s.auxDef_274.aux_sym_27 ((k • z).aux_decl_133 ρ.toNNReal)) + ρ * o' := by
    have h1 := dist_le_lem_5 (U.s.auxDef_274.aux_sym_27 (U.aux_sym_3989 i).1) (U.s.auxDef_274.aux_sym_27 (k • z))
      (U.s.auxDef_274.aux_sym_27 ((k • z).aux_decl_133 ρ.toNNReal))
    rw [hnr] at h1
    have hd := U.s.auxDef_274.res.dist_le_lem_162 (k • z) ((k • z).aux_decl_133 ρ.toNNReal)
    have h3 : aux_sym_2804 (U.aux_sym_3989 i).1 * dist (U.s.auxDef_274.aux_sym_27 (k • z)) (U.s.auxDef_274.aux_sym_27 ((k • z).aux_decl_133 ρ.toNNReal)) ≤
        ρ * o' := mul_le_mul (U.norm_le i).1 (hd.trans aux_sym_5488) dist_nonneg hρ
    linarith
  have h_step_47938 : (U.s.auxDef_274.aux_sym_27 (U.aux_sym_3989 i).1).aux_sym_181 = 0 := by
    rw [(U.s.auxDef_274.res.aux_eq_lem_3563 _).1]
    exact AuxNs3976.aux_eq_zero_lem_303 U i
  have h_step_31129 : AuxNs6681 J ((k • z).aux_decl_133 ρ.toNNReal) := of_nnreal_finset_lem_5 h_step_49685 _
  have aux_sym_1216 : aux_sym_6129 (U.s.auxDef_274.aux_sym_27 (U.aux_sym_3989 i).1) (U.s.auxDef_274.aux_sym_27 ((k • z).aux_decl_133 ρ.toNNReal)) ≤
      2 * ρ * U.e := by
    refine AuxNs3976.aux_le_lem_7753 hρ ?_ h_step_47938 fun a => ?_
    · show aux_sym_740 (U.s.auxDef_274.res.auxDef_6224 ((k • z).aux_decl_133 ρ.toNNReal)) ρ
      rw [U.s.auxDef_274.res.eq_of_nnreal_lem_417]
      have h1 := of_nnreal_lem_88 ρ.toNNReal (U.s.auxDef_274.res.auxDef_6224 (k • z))
      rwa [Real.coe_toNNReal _ hρ] at h1
    · show aux_sym_6129 _ (aux_sym_6440.aux_sym_294 ((U.s.auxDef_274.res.auxDef_6224 ((k • z).aux_decl_133 ρ.toNNReal)).step a)).aux_sym_2728 ≤ _
      rw [U.s.auxDef_274.res.aux_sym_4084]
      have h1 := AuxNs3976.le_of_finset_lem_22 U i h_step_35628.symm h_step_31129 a
      rwa [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_2540, h_step_47938, neg_zero, zero_mul, add_zero] at h1
  have hθ : 0 ≤ ρ * U.θ := mul_nonneg hρ U.fld_2680.le
  calc aux_sym_6129 (U.s.auxDef_274.aux_sym_27 y) (U.s.auxDef_274.aux_sym_27 z) = aux_sym_6129 (U.s.auxDef_274.aux_sym_27 (k • y)) (U.s.auxDef_274.aux_sym_27 (k • z)) :=
        (hip y z).symm
    _ ≤ 2 * ρ * U.e + ρ * U.θ + ρ * o' := by linarith
    _ ≤ γ + ρ * o' := by nlinarith

end AuxStruct10

end aux_sym_10207.AuxNs1824
