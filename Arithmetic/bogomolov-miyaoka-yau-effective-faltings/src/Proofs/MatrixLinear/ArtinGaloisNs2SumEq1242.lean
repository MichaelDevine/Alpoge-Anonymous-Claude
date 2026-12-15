import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 CoreArithmeticNs12
open scoped NNReal Matrix

namespace MatrixLinearNs2612

variable {Ω : Type} [Field Ω] {r s : ℕ}

theorem sum_eq_lem_1242 (a : Fin s → Ω) : ∑ i, a i • Pi.basisFun Ω (Fin s) i = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem matrix_linear_eq_lem_1046 (b : Valuation Ω ℝ≥0) :
    MatrixLinearNs1310 b (fun w : Fin s → Ω => Finset.univ.sup fun a => b (w a)) (Pi.basisFun Ω (Fin s)) := by
  intro a
  simp only [sum_eq_lem_1242]

theorem matrix_det_le_lem_28 (b : Valuation Ω ℝ≥0) (M : Matrix (Fin r) (Fin r) Ω) (hM : ∀ i j, b (M i j) ≤ 1) :
    b M.det ≤ 1 := by
  let M' : Matrix (Fin r) (Fin r) b.integer := fun i j => ⟨M i j, hM i j⟩
  have hM' : M = b.integer.subtype.mapMatrix M' := by
    ext i j
    rfl
  rw [hM', ← RingHom.map_det]
  exact M'.det.2

section IsPrimeSpectrumIdealNormIdealExistsPred50

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem matrix_linear_eq_lem_1108 : MatrixLinearLocalNs (fun (b : ArtinGaloisDefsNs6 L t) (w : Fin s → Ω) => Finset.univ.sup fun a => b.1 (w a)) ⊤ := by
  refine ⟨fun b => ⟨s, Pi.basisFun Ω (Fin s), (Pi.basisFun Ω (Fin s)).span_eq, matrix_linear_eq_lem_1046 b.1⟩,
    CoreArithmeticNs172.IsWittSubspaceLePred2, s, Pi.basisFun Ω (Fin s), (Pi.basisFun Ω (Fin s)).span_eq, ?_,
    1, one_ne_zero, fun b _ => matrix_linear_eq_lem_1046 b.1⟩
  intro γ b b' h_cont_hyp_126 a
  simp only [sum_eq_lem_1242]
  exact Finset.sup_congr rfl fun i _ => h_cont_hyp_126 (a i)

theorem matrix_linear_eq_of_matrix_lem_890 (k : DegStruct10) (h : CoreArithmeticValuesNs L t) {ν : ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0}
    (hν : MatrixLinearLocalNs ν ⊤) (Ξ : Matrix (Fin s) (Fin r) Ω) :
    MatrixLinearLocalNs (fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) ⊤ := by
  let g : (Fin r → Ω) →ₗ[Ω] (Fin r → Ω) × (Fin s → Ω) := LinearMap.prod LinearMap.id Ξ.mulVecLin
  have hP := ((k.degree L Ω t h (Fin r → Ω) (Fin s → Ω) (Fin r → Ω)).prod ν _ ⊤ ⊤ hν matrix_linear_eq_lem_1108).1
  have hG := (k.degree L Ω t h ((Fin r → Ω) × (Fin s → Ω)) (Fin r → Ω) (Fin r → Ω)).sub _ _
    (LinearMap.range g) hP (by rw [Submodule.prod_top]; exact le_top)
  have hQ := ((k.degree L Ω t h ((Fin r → Ω) × (Fin s → Ω)) (Fin r → Ω) (Fin r → Ω)).schemes_curves_prop_lem_1224 _
    (LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω)) _ hG).1
  have mvpoly_poly_coeff_eq_lem_106 : (LinearMap.range g).map (LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω)) = ⊤ := by
    rw [← LinearMap.range_comp]
    simp [g]
  rw [mvpoly_poly_coeff_eq_lem_106] at hQ
  refine hQ.congr fun b v _ => ?_
  unfold coreArithmeticDef_68
  have h_closed_hyp_32 : {x | ∃ w ∈ LinearMap.range g, LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω) w = v ∧
      (ν b w.1 ⊔ Finset.univ.sup fun a => b.1 (w.2 a)) = x} =
      {ν b v ⊔ Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)} := by
    ext x
    constructor
    · rintro ⟨w, ⟨z, rfl⟩, hz, rfl⟩
      simp only [g, LinearMap.fst_apply, LinearMap.prod_apply] at hz
      subst hz
      rfl
    · rintro rfl
      exact ⟨g v, ⟨v, rfl⟩, rfl, rfl⟩
  rw [h_closed_hyp_32, csInf_singleton]
  rfl

end IsPrimeSpectrumIdealNormIdealExistsPred50

theorem artin_galois_le_lem_1238 (b : Valuation Ω ℝ≥0) (hN : IsContCompactNormExistsPred Ω (Fin r → Ω) (Fin r → Ω) b)
    {n n' : (Fin r → Ω) → ℝ≥0} (hl : AbelianHeightsNs22 b n ⊤) (hl' : AbelianHeightsNs22 b n' ⊤) {m m' : Matrix (Fin r) (Fin r) Ω}
    (hm : ∀ v, n v ≤ 1 → v ∈ Submodule.span b.integer (Set.range m)) (hm' : ∀ j, n' (m' j) ≤ 1)
    (diff_det_eq_of_matrix_lem_6 : m'.det ≠ 0) : drop n n' (⊤ : Submodule Ω (Fin r → Ω)) ≤ matrixLinearDef_900 (b m'.det) - matrixLinearDef_900 (b m.det) := by
  obtain ⟨r', e, c, hs, he, hce, h_step_hyp_35236⟩ := hN.common n n' ⊤ hl hl'
  have hr : r' = r := by
    have := AbelianHeightsNs22.finrank_matrix_eq_lem he hs
    rw [finrank_top, Module.finrank_fin_fun] at this
    exact this.symm
  subst hr
  rw [h_step_hyp_35236]
  have hc : ∀ k, c k ≠ 0 := by
    intro k hk
    have h1 : n' (c k • e k) = 1 := hce.apply k
    rw [hk, zero_smul, hce.core_arithmetic_eq_zero_lem_6] at h1
    exact zero_ne_one h1
  have hx : ∀ j, ∃ x : Fin r' → Ω, ∑ k, x k • e k = m' j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (hs ▸ Submodule.mem_top)
  choose X hX using hx
  have hy : ∀ k, ∃ y : Fin r' → b.integer, ∑ l, y l • m l = e k := fun k =>
    (Submodule.mem_span_range_iff_exists_fun _).1 (hm _ (he.apply k).le)
  choose Y hY using hy
  let G : Matrix (Fin r') (Fin r') Ω := fun j k => X j k / c k
  let H : Matrix (Fin r') (Fin r') Ω := fun k l => (Y k l : Ω)
  have hG : ∀ j k, b (G j k) ≤ 1 := by
    intro j k
    have h1 := hce fun i => X j i / c i
    have h2 : ∑ i, (X j i / c i) • (c i • e i) = m' j := by
      rw [← hX j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, div_mul_cancel₀ _ (hc i)]
    rw [h2] at h1
    exact (Finset.le_sup (f := fun i => b (X j i / c i)) (Finset.mem_univ k)).trans (h1 ▸ hm' j)
  have hX' : Matrix.of X = G * Matrix.diagonal c := by
    ext j k
    rw [Matrix.of_apply, Matrix.mul_diagonal]
    exact (div_mul_cancel₀ _ (hc k)).symm
  have matrix_linear_eq_zero_lem_1192 : Matrix.of e = H * m := by
    ext k l
    rw [Matrix.of_apply, ← hY k]
    simp only [Finset.sum_apply, Pi.smul_apply, Subring.smul_def, smul_eq_mul]
    rfl
  have h_step_hyp_30710 : m' = Matrix.of X * Matrix.of e := by
    ext j l
    rw [← hX j]
    simp [Matrix.mul_apply]
  have mvpoly_poly_tot_deg_le_lem_206 : m'.det = G.det * (∏ k, c k) * H.det * m.det := by
    rw [h_step_hyp_30710, Matrix.det_mul, hX', matrix_linear_eq_zero_lem_1192, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    ring
  have h_det_ne_zero_hyp_50 : m.det ≠ 0 := fun h0 => diff_det_eq_of_matrix_lem_6 (by rw [mvpoly_poly_tot_deg_le_lem_206, h0, mul_zero])
  have hle : b m'.det ≤ (∏ k, b (c k)) * b m.det := by
    rw [mvpoly_poly_tot_deg_le_lem_206, map_mul, map_mul, map_mul, map_prod]
    have h1 := matrix_det_le_lem_28 b G hG
    have h2 := matrix_det_le_lem_28 b H fun k l => (Y k l).2
    calc b G.det * (∏ k, b (c k)) * b H.det * b m.det
        ≤ 1 * (∏ k, b (c k)) * 1 * b m.det := by gcongr
      _ = (∏ k, b (c k)) * b m.det := by ring
  have hpos : 0 < b m'.det := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff b).2 diff_det_eq_of_matrix_lem_6
  have h_ne_zero_hyp_144 : ∀ k ∈ Finset.univ, b (c k) ≠ 0 := fun k _ => (Valuation.ne_zero_iff b).2 (hc k)
  have h_step_hyp_13410 : b m.det ≠ 0 := (Valuation.ne_zero_iff b).2 h_det_ne_zero_hyp_50
  have h3 := log_sum_prod_ne_zero_lem hpos hle
  rw [artin_galois_le_lem_1172 (Finset.prod_ne_zero_iff.2 h_ne_zero_hyp_144) h_step_hyp_13410, sum_prod_mem_lem_42 _ _ h_ne_zero_hyp_144] at h3
  linarith

end MatrixLinearNs2612

theorem matrix_linear_eq_lem_522 : IsCoreArithmeticEqPred592 := by
  intro k L Ω _ _ _ t h r ν hν s Ξ
  have hA := MatrixLinearNs2612.matrix_linear_eq_of_matrix_lem_890 k.val_fld_1726 h hν Ξ
  refine ⟨hA, ((k.val_fld_1726.degree L Ω t h (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)).drop_eq _ _ _ hν hA).1, ?_⟩
  intro b m m' hm hm' diff_det_eq_of_matrix_lem_6
  exact MatrixLinearNs2612.artin_galois_le_lem_1238 b.1 (k.val_fld_1726.norm Ω (Fin r → Ω) (Fin r → Ω) b.1) (hν.1 b) (hA.1 b) hm
    (fun j => sup_le (hm' j).1 (Finset.sup_le fun a _ => (hm' j).2 a)) diff_det_eq_of_matrix_lem_6

end Arithmetic2.Parshin.ArtinGaloisNs2
