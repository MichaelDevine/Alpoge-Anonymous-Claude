import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 AuxNs36
open scoped NNReal Matrix

namespace AuxNs6155

variable {Ω : Type} [Field Ω] {r s : ℕ}

theorem sum_eq_lem_435 (a : Fin s → Ω) : ∑ i, a i • Pi.basisFun Ω (Fin s) i = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem finset_of_valuation_nnreal_lem_2 (b : Valuation Ω ℝ≥0) :
    AuxNs3290 b (fun w : Fin s → Ω => Finset.univ.sup fun a => b (w a)) (Pi.basisFun Ω (Fin s)) := by
  intro a
  simp only [sum_eq_lem_435]

theorem det_le_of_matrix_lem_11 (b : Valuation Ω ℝ≥0) (M : Matrix (Fin r) (Fin r) Ω) (hM : ∀ i j, b (M i j) ≤ 1) :
    b M.det ≤ 1 := by
  let M' : Matrix (Fin r) (Fin r) b.integer := fun i j => ⟨M i j, hM i j⟩
  have hM' : M = b.integer.subtype.mapMatrix M' := by
    ext i j
    rfl
  rw [hM', ← RingHom.map_det]
  exact M'.det.2

section auxDef_12271

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem finset_lem_7 : AuxNs1126 (fun (b : aux_sym_3292 L t) (w : Fin s → Ω) => Finset.univ.sup fun a => b.1 (w a)) ⊤ := by
  refine ⟨fun b => ⟨s, Pi.basisFun Ω (Fin s), (Pi.basisFun Ω (Fin s)).span_eq, finset_of_valuation_nnreal_lem_2 b.1⟩,
    AuxNs345.aux_decl_417, s, Pi.basisFun Ω (Fin s), (Pi.basisFun Ω (Fin s)).span_eq, ?_,
    1, one_ne_zero, fun b _ => finset_of_valuation_nnreal_lem_2 b.1⟩
  intro γ b b' h_step_27897 a
  simp only [sum_eq_lem_435]
  exact Finset.sup_congr rfl fun i _ => h_step_27897 (a i)

theorem finset_of_matrix_nnreal_lem (k : ValuationNormNnrealStruct) (h : AuxNs311 L t) {ν : aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0}
    (hν : AuxNs1126 ν ⊤) (Ξ : Matrix (Fin s) (Fin r) Ω) :
    AuxNs1126 (fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) ⊤ := by
  let g : (Fin r → Ω) →ₗ[Ω] (Fin r → Ω) × (Fin s → Ω) := LinearMap.prod LinearMap.id Ξ.mulVecLin
  have hP := ((k.degree L Ω t h (Fin r → Ω) (Fin s → Ω) (Fin r → Ω)).prod ν _ ⊤ ⊤ hν finset_lem_7).1
  have hG := (k.degree L Ω t h ((Fin r → Ω) × (Fin s → Ω)) (Fin r → Ω) (Fin r → Ω)).sub _ _
    (LinearMap.range g) hP (by rw [Submodule.prod_top]; exact le_top)
  have hQ := ((k.degree L Ω t h ((Fin r → Ω) × (Fin s → Ω)) (Fin r → Ω) (Fin r → Ω)).aux_sym_8109 _
    (LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω)) _ hG).1
  have aux_sym_5060 : (LinearMap.range g).map (LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω)) = ⊤ := by
    rw [← LinearMap.range_comp]
    simp [g]
  rw [aux_sym_5060] at hQ
  refine hQ.congr fun b v _ => ?_
  unfold aux_decl_310
  have h_step_10179 : {x | ∃ w ∈ LinearMap.range g, LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω) w = v ∧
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
  rw [h_step_10179, csInf_singleton]
  rfl

end auxDef_12271

theorem aux_sym_3899 (b : Valuation Ω ℝ≥0) (hN : aux_decl_590 Ω (Fin r → Ω) (Fin r → Ω) b)
    {n n' : (Fin r → Ω) → ℝ≥0} (hl : AuxNs420 b n ⊤) (hl' : AuxNs420 b n' ⊤) {m m' : Matrix (Fin r) (Fin r) Ω}
    (hm : ∀ v, n v ≤ 1 → v ∈ Submodule.span b.integer (Set.range m)) (hm' : ∀ j, n' (m' j) ≤ 1)
    (aux_sym_6395 : m'.det ≠ 0) : drop n n' (⊤ : Submodule Ω (Fin r → Ω)) ≤ aux_sym_6360 (b m'.det) - aux_sym_6360 (b m.det) := by
  obtain ⟨r', e, c, hs, he, hce, h_step_31071⟩ := hN.common n n' ⊤ hl hl'
  have hr : r' = r := by
    have := AuxNs420.finrank_eq_lem he hs
    rw [finrank_top, Module.finrank_fin_fun] at this
    exact this.symm
  subst hr
  rw [h_step_31071]
  have hc : ∀ k, c k ≠ 0 := by
    intro k hk
    have h1 : n' (c k • e k) = 1 := hce.apply k
    rw [hk, zero_smul, hce.aux_eq_zero_lem_15] at h1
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
  have aux_sym_7719 : Matrix.of e = H * m := by
    ext k l
    rw [Matrix.of_apply, ← hY k]
    simp only [Finset.sum_apply, Pi.smul_apply, Subring.smul_def, smul_eq_mul]
    rfl
  have h_step_27109 : m' = Matrix.of X * Matrix.of e := by
    ext j l
    rw [← hX j]
    simp [Matrix.mul_apply]
  have aux_sym_8200 : m'.det = G.det * (∏ k, c k) * H.det * m.det := by
    rw [h_step_27109, Matrix.det_mul, hX', aux_sym_7719, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    ring
  have h_step_45463 : m.det ≠ 0 := fun h0 => aux_sym_6395 (by rw [aux_sym_8200, h0, mul_zero])
  have hle : b m'.det ≤ (∏ k, b (c k)) * b m.det := by
    rw [aux_sym_8200, map_mul, map_mul, map_mul, map_prod]
    have h1 := det_le_of_matrix_lem_11 b G hG
    have h2 := det_le_of_matrix_lem_11 b H fun k l => (Y k l).2
    calc b G.det * (∏ k, b (c k)) * b H.det * b m.det
        ≤ 1 * (∏ k, b (c k)) * 1 * b m.det := by gcongr
      _ = (∏ k, b (c k)) * b m.det := by ring
  have hpos : 0 < b m'.det := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff b).2 aux_sym_6395
  have h_step_4310 : ∀ k ∈ Finset.univ, b (c k) ≠ 0 := fun k _ => (Valuation.ne_zero_iff b).2 (hc k)
  have h_step_11822 : b m.det ≠ 0 := (Valuation.ne_zero_iff b).2 h_step_45463
  have h3 := aux_sym_6850 hpos hle
  rw [aux_lem_10854 (Finset.prod_ne_zero_iff.2 h_step_4310) h_step_11822, sum_prod_eq_of_nnreal_lem _ _ h_step_4310] at h3
  linarith

end AuxNs6155

theorem aux_sym_633 : auxDef_2862 := by
  intro k L Ω _ _ _ t h r ν hν s Ξ
  have hA := AuxNs6155.finset_of_matrix_nnreal_lem k.fld_761 h hν Ξ
  refine ⟨hA, ((k.fld_761.degree L Ω t h (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)).drop_eq _ _ _ hν hA).1, ?_⟩
  intro b m m' hm hm' aux_sym_6395
  exact AuxNs6155.aux_sym_3899 b.1 (k.fld_761.norm Ω (Fin r → Ω) (Fin r → Ω) b.1) (hν.1 b) (hA.1 b) hm
    (fun j => sup_le (hm' j).1 (Finset.sup_le fun a _ => (hm' j).2 a)) aux_sym_6395

end aux_sym_5167.AuxNs6225.AuxNs18
