import Proofs.MatrixLinear.AbelianHeightsNs112MatrixLinearLe
import Proofs.CoreArithmetic.WittSubspaceLawsNs2Done
import Proofs.CombinatoricsGraph.WittSubspaceNs2CombinatoricsGraph968

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112

open Module CoreArithmeticNs3662 NumberField DynamicalSetting WittSubspaceNs2 WittSubspaceLawsNs2
open scoped Classical

variable {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] {X : Frame ArtinGaloisStruct462 K} {s r : ℕ} {b : Fin s → ArtinGaloisStruct462}

theorem matrix_linear_le_lem_218 {v : ArtinGaloisStruct462 → ℝ} {N w : ℕ} {f : Fin r → K} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ Q : Fin r → Place ArtinGaloisStruct462 K, (∀ j, (Q j).suppSumProdDef 0 X.x) → a * wittSubspaceDef_946 v X b w f Q ≤ c) : a * IsWittSubspaceEqPred1374 v X b N w f ≤ c := by
  rw [IsWittSubspaceEqPred1374, Real.mul_iSup_of_nonneg ha]
  exact Real.iSup_le (fun Q => h _ fun j => (Q.2 j).1) hc

theorem det_sum_eq_of_matrix_lem_40 [MatrixLinearNs232 ArtinGaloisStruct462 K] (c : LinearRecurrenceNs64) (eq : IsSumProdExistsPred10) (hb : MatrixLinearNs118 X b) (v : AbsoluteValue ArtinGaloisStruct462 ℝ) {w : ℕ}
    (hw : 0 < w) {f : Fin r → K} (hf : ∀ j, f j ∈ X.R w 0) (γ : Matrix (Fin r) (Fin r) ArtinGaloisStruct462) {Q : Fin r → Place ArtinGaloisStruct462 K}
    (hQ : ∀ j, (Q j).suppSumProdDef 0 X.x) : wittSubspaceDef_946 v X b w (fun i => ∑ j, γ i j • f j) Q = v γ.det * wittSubspaceDef_946 v X b w f Q := by
  unfold wittSubspaceDef_946
  by_cases h : ∃ j, (Q j).val X.x ∈ Set.range b
  · obtain ⟨j, l, hl⟩ := h
    have h0 : (⨅ l, v ((Q j).val X.x - b l)) = 0 := le_antisymm
      ((ciInf_le (Set.finite_range _).bddBelow l).trans_eq (by rw [hl, sub_self, map_zero]))
      (Real.iInf_nonneg fun l => v.nonneg _)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h0]; exact zero_pow hw.ne'), mul_zero, mul_zero, mul_zero]
  rw [← mul_assoc, ← map_mul, ← Matrix.det_mul]
  congr 3
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply, CombinatoricsGraphNs554.sum_mem_lem_4 c (Q j) f (γ i) fun k =>
    (eq K X s b hb w (f k) (hf k) (Q j) (hQ j) fun e => h ⟨j, e⟩).1]
  simp

theorem matrix_log_inj_exists_lem (G : WittSubspaceLawsNs2.PolynomialRingsStruct232) : IsLogExistsPred30 := by
  intro g N₀
  have fl := ArtinGaloisNs2046 G.val G.val_fld_4332 (ArtinGaloisNs1892 G.polynomial_rings_mem_of_has_deriv_deriv_lem G.val G.val_fld_4736.eq artin_galois_eq_lem_1092)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (33 * N₀ ^ 2).factorial ^ (33 * N₀ ^ 2 + 1) := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c : ℕ, c = N₀.factorial ^ (N₀ ^ 2 * 32 + 1) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hc ▸ pow_ne_zero _ (Nat.factorial_ne_zero _)
  have h_ne_zero_hyp_170 : c' ≠ 0 := hc' ▸ pow_ne_zero _ (Nat.factorial_ne_zero _)
  refine ⟨(c ^ 3 * c') ^ dim g 32, by positivity, fun F K _ _ _ _ _ _ n C X s b v y hP core_arithmetic_eq_lem_15176 hS a ha => ?_⟩
  have hN := Nat.le_self_pow two_ne_zero N₀
  have one : ∀ (w : ℕ) φ, 0 < w → w ≤ 32 → φ ∈ X.R w 0 ∧ ArtinGaloisNs1088 v X b (33 * N₀ ^ 2) w φ → (c : ArtinGaloisStruct462) • φ ∈ X.R w 0 ∧
      ∀ V : ValuationSubring K, IsArtinGaloisPropPred20 V v → ∃ d ∈ V, ∃ u ∈ Finset.univ.image fun i => X.x - algebraMap ArtinGaloisStruct462 K (b i),
        (c : ArtinGaloisStruct462) • φ = d * (X.D u / u) ^ w := fun w φ h0 h1 h => ⟨Submodule.smul_mem _ _ h.1, fun V hV => by
    obtain ⟨i, hi⟩ := fl N₀ _ w K X s b hP.branch hP.le (by nlinarith) h0 v core_arithmetic_eq_lem_15176 φ h.1 h.2 V hV
    have hD : X.D (X.x - algebraMap ArtinGaloisStruct462 K (b i)) = 1 := by rw [map_sub, X.hD, X.D.map_algebraMap, sub_zero]
    have hu : X.x - algebraMap ArtinGaloisStruct462 K (b i) ≠ 0 := fun e => by simp [e] at hD
    refine ⟨_, hi, _, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [hD, mul_assoc, ← mul_pow, mul_one_div_cancel hu, one_pow, mul_one, Algebra.smul_def, map_natCast, hc]
    push_cast
    rfl⟩
  obtain ⟨e, γ, he, hγ, hy⟩ := hS (fun i => (c : ArtinGaloisStruct462) • a i) _ fun i => ⟨one 7 _ (by omega) (by omega) (ha i).1,
    one 7 _ (by omega) (by omega) (ha i).2.1, one 17 _ (by omega) (by omega) (ha i).2.2⟩
  have q0 : (c : ArtinGaloisStruct462) ≠ 0 := Nat.cast_ne_zero.2 c0
  have p0 := v.pos q0
  have p1 : 0 < v c' := v.pos (Nat.cast_ne_zero.2 h_ne_zero_hyp_170)
  have hw : (fun i => deriv_dvd_lem X (a i)) = fun i => ∑ j, (((c : ArtinGaloisStruct462) ^ 3)⁻¹ • γ) i j • e j := funext fun i => by
    simp only [Matrix.smul_apply, smul_assoc, ← Finset.smul_sum, ← hγ]
    rw [eq_inv_smul_iff₀ (pow_ne_zero 3 q0)]
    simp only [deriv_dvd_lem, Prod.smul_fst, Prod.smul_snd, Derivation.map_smul]
    simp only [Algebra.smul_def, map_pow]
    ring
  refine matrix_linear_le_lem_218 (Real.exp_pos _).le one_pos.le fun Q hQ => ?_
  have h := (G.val_fld_2814 K X s b hP.branch v 32 _ e 1 (v c')⁻¹ (by omega) (by positivity) (fun j => (he j).1)
    (fun i Q hQ ρ hρ hb => by
      have h := G.val_fld_4736.fin K X s b hP.branch v N₀ 32 core_arithmetic_eq_lem_15176 (le_self_add.trans hP.le) _ (he i).1 (he i).2 Q hQ ρ hρ hb
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rwa [← one_div, le_div_iff₀' p1, hc', Nat.cast_pow, map_pow]) Q hQ).2 core_arithmetic_eq_lem_15176
  rw [Matrix.det_one, map_one, one_mul] at h
  rw [hw, det_sum_eq_of_matrix_lem_40 G.polynomial_rings_mem_of_has_deriv_deriv_lem G.val_fld_4736.eq hP.branch v (w := 32) (by omega) (fun j => (he j).1) _ hQ, Matrix.det_smul, Real.exp_add,
    Real.exp_log (v.pos (Nat.cast_ne_zero.2 (by positivity)))]
  simp only [Nat.cast_pow, Nat.cast_mul, map_mul, map_pow, map_inv₀, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)).trans
    (hy.trans_eq' ?_)
  rw [mul_pow, inv_pow, inv_pow]
  field_simp

end Arithmetic2.Parshin.AbelianHeightsNs112
