module
public import Proofs.ArtinGalois.CurvesDefsSubmoduleCoeffWitt
public import Proofs.ArtinGalois.ArtinGaloisNs1906ArtinGaloisEq
import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128
open Corollaries.Curves.ArtinGaloisNs1906

section Dual
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def matrixDef_16 (P : F[X][X]) {m : ℕ} (A : Fin (m + 1) → F[X][X])
    (B : Fin (m + 1) → F[X]) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F[X] :=
  Matrix.of fun l b => (∏ k ∈ Finset.univ.erase l, B k) * (∏ k ∈ Finset.univ.erase b, B k) *
    coeffNatDegSumDef_16 P (A l * A b)

private theorem artin_galois_eq_lem_7426 (t : K) (p : F[X]) :
    ((aeval (AdjoinSimple.gen F t) p : F⟮t⟯) : K) = aeval t p := by
  simp

private theorem artin_galois_eq_lem_8078 (t : K) (p : F[X]) (x : K) :
    aeval t p * x = (aeval (AdjoinSimple.gen F t) p : F⟮t⟯) • x := by
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, artin_galois_eq_lem_7426]

private theorem artin_galois_eq_lem_8154 (𝓑 : CombinatoricsGraphNs10 F K) (l l' a : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l' * 𝓑.dual a) =
      aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l l' a) := by
  rw [𝓑.mul_eq l l', Finset.sum_mul, map_sum]
  simp_rw [mul_assoc, artin_galois_eq_lem_8078, map_smul, 𝓑.artin_galois_eq_lem_924, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  simp

private theorem deriv_eq_zero_lem_100 (𝓑 : CombinatoricsGraphNs10 F K) {P : F[X][X]} {y : K}
    (hM : IsModel P 𝓑.t y) (hm : P.Monic) (A : Fin (𝓑.m + 1) → F[X][X])
    (B : Fin (𝓑.m + 1) → F[X]) (hB : ∀ l, B l ≠ 0)
    (hAB : ∀ l, aeval 𝓑.t (B l) * 𝓑.ω l = (A l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y) :
    (matrixDef_16 P A B).det ≠ 0 ∧ ∀ a, aeval 𝓑.t (matrixDef_16 P A B).det * 𝓑.dual a =
      (∑ b, C ((matrixDef_16 P A B).adjugate b a * (∏ k, B k) *
        ∏ k ∈ Finset.univ.erase b, B k) *
        A b).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y := by
  classical
  have hinj := transcendental_iff_injective.1 hM.transcendental
  have hB0 : ∀ l, aeval 𝓑.t (B l) ≠ 0 := fun l h => hB l (hinj (by rw [h, map_zero]))
  set β : K := aeval 𝓑.t (∏ k, B k) with hβ
  have h_ne_zero_hyp_1696 : β ≠ 0 := by
    rw [hβ, map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hB0 k
  have hcol : ∀ b,
      aeval 𝓑.t (∏ k ∈ Finset.univ.erase b, B k) * aeval 𝓑.t (B b) = β := by
    intro b; rw [hβ, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
  have matrix_linear_mem_lem_1702 : ∀ l b, aeval 𝓑.t (coeffNatDegSumDef_16 P (A l * A b)) = aeval 𝓑.t (B l * B b) *
      ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) := by
    intro l b
    rw [← combinatorics_graph_eq_lem_720 hM hm, eval₂_mul, ← hAB, ← hAB]
    have h : aeval 𝓑.t (B l) * 𝓑.ω l * (aeval 𝓑.t (B b) * 𝓑.ω b) =
        aeval 𝓑.t (B l * B b) * (𝓑.ω l * 𝓑.ω b) := by
      simp only [map_mul]; ring
    rw [h, artin_galois_eq_lem_8078, map_smul, smul_eq_mul, IntermediateField.coe_mul, artin_galois_eq_lem_7426]
  set M : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K :=
    (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom.mapMatrix (matrixDef_16 P A B) with h_step_hyp_22732
  have h_exp_hyp_50 : ∀ l b,
      M l b = β ^ 2 * ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) := by
    intro l b
    simp only [h_step_hyp_22732, RingHom.mapMatrix_apply, Matrix.map_apply, matrixDef_16, Matrix.of_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [map_mul, map_mul, matrix_linear_mem_lem_1702, map_mul]
    linear_combination ((aeval 𝓑.t) (∏ k ∈ Finset.univ.erase b, B k) * (aeval 𝓑.t) (B b) *
      ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K)) * hcol l +
      (β * ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K)) * hcol b
  set c : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K :=
    Matrix.of fun b a => ((𝓑.ω.repr (𝓑.dual a) b : F⟮𝓑.t⟯) : K) with hc
  have h_sum_hyp_218 : ∀ a, 𝓑.dual a = ∑ b, c b a * 𝓑.ω b := by
    intro a
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual a)]
    simp [hc, Algebra.smul_def]
  have h_ne_zero_hyp_806 : M * c = β ^ 2 • (1 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K) := by
    ext l a
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp_rw [h_exp_hyp_50, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.dual a) : F⟮𝓑.t⟯) : K) =
        ∑ b, ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) * c b a := by
      rw [h_sum_hyp_218 a, Finset.mul_sum, map_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hs : (((𝓑.ω.repr (𝓑.dual a)) b : F⟮𝓑.t⟯) : K) * 𝓑.ω b =
          (𝓑.ω.repr (𝓑.dual a)) b • 𝓑.ω b := by
        rw [Algebra.smul_def]; rfl
      simp only [hc, Matrix.of_apply]
      rw [hs, mul_smul_comm, map_smul, smul_eq_mul]
      rw [IntermediateField.coe_mul, mul_comm]
    rw [← h1, 𝓑.artin_galois_eq_lem_924]
    split_ifs <;> simp
  have diff_det_eq_of_matrix_lem_6 : M.det * c.det = β ^ (2 * (𝓑.m + 1)) := by
    rw [← Matrix.det_mul, h_ne_zero_hyp_806, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      pow_mul]
  have hMdet : M.det ≠ 0 := fun h => by
    rw [h, zero_mul] at diff_det_eq_of_matrix_lem_6; exact pow_ne_zero _ h_ne_zero_hyp_1696 diff_det_eq_of_matrix_lem_6.symm
  have h_step_hyp_57910 : aeval 𝓑.t (matrixDef_16 P A B).det = M.det := by
    rw [h_step_hyp_22732, ← RingHom.map_det]; rfl
  refine ⟨fun h => hMdet (by rw [← h_step_hyp_57910, h, map_zero]), fun a => ?_⟩
  have hadj : M.det • c = β ^ 2 • M.adjugate := by
    calc M.det • c = (M.adjugate * M) * c := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = M.adjugate * (M * c) := Matrix.mul_assoc _ _ _
      _ = β ^ 2 • M.adjugate := by rw [h_ne_zero_hyp_806, Matrix.mul_smul, Matrix.mul_one]
  have h_eq_hyp_3164 : ∀ b, M.det * c b a = β ^ 2 * M.adjugate b a := fun b => by
    have h := congrFun (congrFun hadj b) a
    simpa using h
  have h_step_hyp_15556 : ∀ b, aeval 𝓑.t ((matrixDef_16 P A B).adjugate b a) = M.adjugate b a := by
    intro b; rw [h_step_hyp_22732, ← RingHom.map_adjugate]; rfl
  rw [h_step_hyp_57910, h_sum_hyp_218 a, Finset.mul_sum, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval₂_mul, eval₂_C, ← hAB b]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
  rw [← mul_assoc, h_eq_hyp_3164 b, h_step_hyp_15556, ← hβ]
  linear_combination (-(M.adjugate b a * β * 𝓑.ω b)) * hcol b

private theorem coeff_nat_deg_prop_of_sum_lem (𝓑 : CombinatoricsGraphNs10 F K) {P : F[X][X]} {y : K} (hM : IsModel P 𝓑.t y)
    (hm : P.Monic) (A : Fin (𝓑.m + 1) → F[X][X]) (B : Fin (𝓑.m + 1) → F[X])
    (A' : Fin (𝓑.m + 1) → F[X][X]) (B' : Fin (𝓑.m + 1) → F[X])
    (hAB : ∀ l, aeval 𝓑.t (B l) * 𝓑.ω l = (A l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y)
    (hAB' : ∀ l, aeval 𝓑.t (B' l) * 𝓑.dual l =
      (A' l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y) (l l' a : Fin (𝓑.m + 1)) :
    B l * B l' * B' a * 𝓑.table l l' a = coeffNatDegSumDef_16 P (A l * A l' * A' a) := by
  apply (transcendental_iff_injective.1 hM.transcendental)
  rw [← combinatorics_graph_eq_lem_720 hM hm, eval₂_mul, eval₂_mul, ← hAB, ← hAB, ← hAB']
  have h : aeval 𝓑.t (B l) * 𝓑.ω l * (aeval 𝓑.t (B l') * 𝓑.ω l') *
      (aeval 𝓑.t (B' a) * 𝓑.dual a) =
      aeval 𝓑.t (B l * B l' * B' a) * (𝓑.ω l * 𝓑.ω l' * 𝓑.dual a) := by
    simp only [map_mul]; ring
  rw [h, artin_galois_eq_lem_8078, map_smul, artin_galois_eq_lem_8154, smul_eq_mul, IntermediateField.coe_mul,
    artin_galois_eq_lem_7426, artin_galois_eq_lem_7426, map_mul]

end Dual

section Main
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
variable {G : ℕ → ℕ} {g : ℕ} {H : ℝ}

private theorem artin_galois_exists_lem_388 (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {t y f : K} (h : CoreArithmeticNs42 F t y g H f) :
    ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ IsArtinGaloisLePred166 G g 1 H A ∧ IsArtinGaloisEqPred1538 G g 1 H B ∧
      aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, hAB⟩ := h
  have hg : g ≤ G^[1] g := hG.core_arithmetic_le_lem_262 1 g
  have h1 : 1 ≤ G^[1] g := by
    rw [Function.iterate_one]; exact Nat.one_le_of_lt (hG.core_arithmetic_le_lem_36 g)
  have h_eq_hyp_8490 : (1 : ℝ) ≤ ((G^[1] g : ℕ) : ℝ) := by exact_mod_cast h1
  have h_log_le_hyp_144 : H ≤ ((G^[1] g : ℕ) : ℝ) * (1 + H) := by nlinarith
  exact ⟨A, B, hB,
    ⟨hA.1.trans hg, fun i => ⟨(hA.2 i).trans hg, fun j => (h_step_hyp_20170 i j).trans h_log_le_hyp_144⟩⟩,
    ⟨h_step_hyp_16512.trans hg, fun j => (h_mvpoly_poly_ne_zero_hyp j).trans h_log_le_hyp_144⟩, hAB⟩

private theorem artin_galois_prop_lem_794 (hH : 0 ≤ H) {G' : ℕ → ℕ} {k : ℕ} (hk : G^[k] g ≤ G' g)
    {t y f : K}
    {A : F[X][X]} {B : F[X]} (hB : B ≠ 0) (hA : IsArtinGaloisLePred166 G g k H A) (h_coeff_nat_deg_eq_hyp_2 : IsArtinGaloisEqPred1538 G g k H B)
    (hAB : aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) :
    CoreArithmeticNs42 F t y (G' g) (G' g * (1 + H)) f := by
  have hc : ((G^[k] g : ℕ) : ℝ) * (1 + H) ≤ (G' g : ℝ) * (1 + H) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)
  exact ⟨A, B, hB, ⟨hA.1.trans hk, fun i => (hA.2 i).1.trans hk⟩, h_coeff_nat_deg_eq_hyp_2.1.trans hk,
    fun i j => ((hA.2 i).2 j).trans hc, fun j => (h_coeff_nat_deg_eq_hyp_2.2 j).trans hc, hAB⟩

end Main

theorem artin_galois_eq_lem_7320 : IsArtinGaloisEqPred1518 := by
  intro G G' hGG' F K _ _ _ _ 𝓑 P y g H hC hM h_step_hyp_18768 IsPolyCoeffNatDegLePred6 h_eq_hyp_7622 hd
  have hG : CoreArithmeticNs3170 G := hGG'.1
  have hG' : ∀ k ≤ 99, G^[k] g ≤ G' g := fun k hk => (hG.up le_rfl hk).trans (hGG'.2 g)
  have h_le_hyp_6706 : 0 ≤ height_2 P :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => log_height_le_lem_88 _
  have h_ne_zero_hyp_280 : 0 ≤ H := h_le_hyp_6706.trans h_eq_hyp_7622
  have hPc : ∀ i j, ht ((P.coeff i).coeff j) ≤ H := by
    intro i j
    refine le_trans ?_ h_eq_hyp_7622
    by_cases hi : P.coeff i = 0
    · rw [hi, coeff_zero, mvpoly_poly_sum_ne_zero_lem_2]; exact h_le_hyp_6706
    by_cases hj : (P.coeff i).coeff j = 0
    · rw [hj, mvpoly_poly_sum_ne_zero_lem_2]; exact h_le_hyp_6706
    exact le_trans (Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
      (fun j _ => log_height_le_lem_88 _) (mem_support_iff.mpr hj))
      (Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
        (fun i _ => Finset.sum_nonneg fun j _ => log_height_le_lem_88 _) (mem_support_iff.mpr hi))
  have core_arithmetic_le_lem_1142 : 0 < P.natDegree := hM.natDegree_pos
  have hnm : P.natDegree = 𝓑.m + 1 := by
    rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hg1 : ∀ k, g ≤ G^[k] g := fun k => hG.core_arithmetic_le_lem_262 k g
  have hm1 : 𝓑.m + 1 ≤ G^[1] g := by rw [← hnm]; exact IsPolyCoeffNatDegLePred6.1.trans (hg1 1)
  refine ⟨fun b hb => ?_, fun hω => ?_⟩
  · obtain ⟨A, B, hB, hA, h_coeff_nat_deg_eq_hyp_2, hAB⟩ := artin_galois_exists_lem_388 hG h_ne_zero_hyp_280 hb
    have matrix_linear_mem_lem_1702 := combinatorics_graph_eq_lem_720 hM h_step_hyp_18768 A
    have h_eq_hyp_1296 : ((Algebra.trace F⟮𝓑.t⟯ K (aeval 𝓑.t B * b) : F⟮𝓑.t⟯) : K) =
        aeval 𝓑.t B * ((Algebra.trace F⟮𝓑.t⟯ K b : F⟮𝓑.t⟯) : K) := by
      rw [artin_galois_eq_lem_8078, map_smul, smul_eq_mul, IntermediateField.coe_mul, artin_galois_eq_lem_7426]
    have h_ne_zero_hyp_1976 : (P.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr core_arithmetic_le_lem_1142.ne'
    have hB' : IsArtinGaloisEqPred1538 G g 2 H ((P.natDegree : F[X]) * B) :=
      artin_galois_prop_lem_1086 hG h_ne_zero_hyp_280 (IsPolyCoeffNatDegLePred6.1.trans (hg1 1)) h_coeff_nat_deg_eq_hyp_2
    have core_arithmetic_prop_lem_1342 : IsArtinGaloisEqPred1538 G g 8 H (coeffNatDegSumDef_16 P A) := artin_galois_prop_of_coeff_nat_deg_lem_8 hG h_ne_zero_hyp_280 h_step_hyp_18768 core_arithmetic_le_lem_1142 IsPolyCoeffNatDegLePred6 hPc hA
    have hA' : IsArtinGaloisLePred166 G g 10 H (C (P.natDegree : F[X]) * A - C (coeffNatDegSumDef_16 P A)) := by
      refine ⟨?_, fun i => ?_⟩
      · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (hG.up le_rfl (by norm_num)))
        · rw [natDegree_C]; exact Nat.zero_le _
      · rw [coeff_sub, coeff_C_mul, coeff_C]
        have h1 : IsArtinGaloisEqPred1538 G g 9 H ((P.natDegree : F[X]) * A.coeff i) :=
          artin_galois_prop_lem_484 hG h_ne_zero_hyp_280 (artin_galois_prop_lem_1086 hG h_ne_zero_hyp_280 (IsPolyCoeffNatDegLePred6.1.trans (hg1 1)) (hA.2 i))
            (by norm_num)
        have h2 : IsArtinGaloisEqPred1538 G g 9 H (if i = 0 then coeffNatDegSumDef_16 P A else 0) := by
          split_ifs
          · exact artin_galois_prop_lem_484 hG h_ne_zero_hyp_280 core_arithmetic_prop_lem_1342 (by norm_num)
          · exact combinatorics_graph_le_lem_2644 (by positivity)
        exact artin_galois_prop_lem_1434 hG h_ne_zero_hyp_280 h1 h2
    refine artin_galois_prop_lem_794 h_ne_zero_hyp_280 (hG' 10 (by norm_num)) (mul_ne_zero (Nat.cast_ne_zero.mpr core_arithmetic_le_lem_1142.ne') hB)
      hA' (artin_galois_prop_lem_484 hG h_ne_zero_hyp_280 hB' (by norm_num)) ?_
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at matrix_linear_mem_lem_1702 hAB ⊢
    rw [← matrix_linear_mem_lem_1702, ← hAB, h_eq_hyp_1296, map_mul, map_natCast]
    field_simp
  · choose A B hB hA h_coeff_nat_deg_eq_hyp_2 hAB using fun l => artin_galois_exists_lem_388 (G := G) hG h_ne_zero_hyp_280 (hω l)
    obtain ⟨diff_det_eq_of_matrix_lem_6, h_sum_hyp_218⟩ := deriv_eq_zero_lem_100 𝓑 hM h_step_hyp_18768 A B hB hAB
    have hcard : ∀ s : Finset (Fin (𝓑.m + 1)), s.card ≤ G^[1] g := fun s =>
      (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hm1)
    have hPe : ∀ l, IsArtinGaloisEqPred1538 G g 4 H (∏ k ∈ Finset.univ.erase l, B k) :=
      fun l => prod_mem_of_card_lem_4 hG h_ne_zero_hyp_280 _ _ (hcard _) fun k _ => h_coeff_nat_deg_eq_hyp_2 k
    have h_val_hyp_196 : IsArtinGaloisEqPred1538 G g 4 H (∏ k, B k) := prod_mem_of_card_lem_4 hG h_ne_zero_hyp_280 _ _ (hcard _) fun k _ => h_coeff_nat_deg_eq_hyp_2 k
    have hT : ∀ l b, IsArtinGaloisEqPred1538 G g 14 H (matrixDef_16 P A B l b) := by
      intro l b
      have h1 : IsArtinGaloisEqPred1538 G g 6 H
          ((∏ k ∈ Finset.univ.erase l, B k) * ∏ k ∈ Finset.univ.erase b, B k) :=
        artin_galois_prop_lem_608 hG h_ne_zero_hyp_280 (hPe l) (hPe b)
      have h2 : IsArtinGaloisEqPred1538 G g 12 H (coeffNatDegSumDef_16 P (A l * A b)) :=
        artin_galois_prop_of_coeff_nat_deg_lem_8 hG h_ne_zero_hyp_280 h_step_hyp_18768 core_arithmetic_le_lem_1142 IsPolyCoeffNatDegLePred6 hPc (artin_galois_prop_lem_1704 hG h_ne_zero_hyp_280 (hA l) (hA b))
      simp only [matrixDef_16, Matrix.of_apply]
      exact artin_galois_prop_lem_608 hG h_ne_zero_hyp_280 (artin_galois_prop_lem_484 hG h_ne_zero_hyp_280 h1 (by norm_num)) h2
    have h_le_hyp_9370 : 𝓑.m + 1 ≤ G^[14] g := hG.up hm1 (by norm_num)
    have hdl : IsArtinGaloisEqPred1538 G g 19 H (matrixDef_16 P A B).det := det_prop_of_matrix_lem_38 hG h_ne_zero_hyp_280 _ h_le_hyp_9370 hT
    have hadj : ∀ b a, IsArtinGaloisEqPred1538 G g 19 H ((matrixDef_16 P A B).adjugate b a) :=
      artin_galois_prop_of_matrix_lem_34 hG h_ne_zero_hyp_280 _ h_le_hyp_9370 hT
    set A' : Fin (𝓑.m + 1) → F[X][X] := fun a => ∑ b, C ((matrixDef_16 P A B).adjugate b a *
      (∏ k, B k) * ∏ k ∈ Finset.univ.erase b, B k) * A b with h_step_hyp_33168
    have hA' : ∀ a, IsArtinGaloisLePred166 G g 27 H (A' a) := by
      intro a
      refine sum_mem_of_card_lem_2 hG h_ne_zero_hyp_280 _ _ (hG.up (hcard _) (by norm_num)) fun b _ => ?_
      have h1 : IsArtinGaloisEqPred1538 G g 21 H ((matrixDef_16 P A B).adjugate b a * ∏ k, B k) :=
        artin_galois_prop_lem_608 hG h_ne_zero_hyp_280 (hadj b a) (artin_galois_prop_lem_484 hG h_ne_zero_hyp_280 h_val_hyp_196 (by norm_num))
      have h2 : IsArtinGaloisEqPred1538 G g 23 H ((matrixDef_16 P A B).adjugate b a * (∏ k, B k) *
          ∏ k ∈ Finset.univ.erase b, B k) :=
        artin_galois_prop_lem_608 hG h_ne_zero_hyp_280 h1 (artin_galois_prop_lem_484 hG h_ne_zero_hyp_280 (hPe b) (by norm_num))
      exact artin_galois_prop_lem_146 hG h_ne_zero_hyp_280 h2 (artin_galois_prop_lem_898 hG h_ne_zero_hyp_280 (hA b) (by norm_num))
    have hAB' : ∀ a, aeval 𝓑.t (matrixDef_16 P A B).det * 𝓑.dual a =
        (A' a).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y := h_sum_hyp_218
    refine ⟨fun a => artin_galois_prop_lem_794 h_ne_zero_hyp_280 (hG' 27 (by norm_num)) diff_det_eq_of_matrix_lem_6 (hA' a)
      (artin_galois_prop_lem_484 hG h_ne_zero_hyp_280 hdl (by norm_num)) (hAB' a), fun l l' a j => ?_⟩
    have heq := coeff_nat_deg_prop_of_sum_lem 𝓑 hM h_step_hyp_18768 A B A' (fun _ => (matrixDef_16 P A B).det) hAB hAB' l l' a
    have h_nat_deg_eq_hyp_30 : IsArtinGaloisEqPred1538 G g 21 H (B l * B l') :=
      artin_galois_prop_lem_608 hG h_ne_zero_hyp_280 (artin_galois_prop_lem_484 hG h_ne_zero_hyp_280 (h_coeff_nat_deg_eq_hyp_2 l) (k' := 19) (by norm_num))
        (artin_galois_prop_lem_484 hG h_ne_zero_hyp_280 (h_coeff_nat_deg_eq_hyp_2 l') (k' := 19) (by norm_num))
    have hD : IsArtinGaloisEqPred1538 G g 38 H (B l * B l' * (matrixDef_16 P A B).det) :=
      artin_galois_prop_lem_484 hG h_ne_zero_hyp_280 (artin_galois_prop_lem_608 hG h_ne_zero_hyp_280 h_nat_deg_eq_hyp_30 (artin_galois_prop_lem_484 hG h_ne_zero_hyp_280 hdl (k' := 21) (by norm_num)))
        (by norm_num)
    have h_step_hyp_52294 : IsArtinGaloisEqPred1538 G g 38 H (coeffNatDegSumDef_16 P (A l * A l' * A' a)) :=
      artin_galois_prop_of_coeff_nat_deg_lem_8 hG h_ne_zero_hyp_280 h_step_hyp_18768 core_arithmetic_le_lem_1142 IsPolyCoeffNatDegLePred6 hPc (artin_galois_prop_lem_1704 hG h_ne_zero_hyp_280
        (artin_galois_prop_lem_898 hG h_ne_zero_hyp_280 (artin_galois_prop_lem_1704 hG h_ne_zero_hyp_280 (hA l) (hA l')) (by norm_num)) (hA' a))
    have hQ : (𝓑.table l l' a).natDegree ≤ G^[38] g := by
      by_cases h0 : 𝓑.table l l' a = 0
      · rw [h0, natDegree_zero]; exact Nat.zero_le _
      · have h1 := 𝓑.nat_deg_ne_zero_fld l l' a h0
        have h2 : g + g ≤ G^[1] g := hG.log_le_lem_14 le_rfl le_rfl
        exact hG.up (by linarith [hd l, hd l']) (by norm_num : 1 ≤ 38)
    have hq := artin_galois_prop_of_coeff_nat_deg_lem_16 hG h_ne_zero_hyp_280 (mul_ne_zero (mul_ne_zero (hB l) (hB l')) diff_det_eq_of_matrix_lem_6) hD h_step_hyp_52294.2 hQ heq
    exact (hq.2 j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hG' 43 (by norm_num))
      (by linarith))

end Corollaries.Curves
