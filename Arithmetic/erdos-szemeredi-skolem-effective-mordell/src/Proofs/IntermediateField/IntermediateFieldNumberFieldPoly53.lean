module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation62
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly55
import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892
open AuxNs3019.AuxNs6255.AuxNs4171

section Dual
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def matrixDef_4 (P : F[X][X]) {m : ℕ} (A : Fin (m + 1) → F[X][X])
    (B : Fin (m + 1) → F[X]) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F[X] :=
  Matrix.of fun l b => (∏ k ∈ Finset.univ.erase l, B k) * (∏ k ∈ Finset.univ.erase b, B k) *
    aux_sym_8915 P (A l * A b)

private theorem aeval_eq_of_poly_lem_45 (t : K) (p : F[X]) :
    ((aeval (AdjoinSimple.gen F t) p : F⟮t⟯) : K) = aeval t p := by
  simp

private theorem aeval_eq_of_poly_lem_50 (t : K) (p : F[X]) (x : K) :
    aeval t p * x = (aeval (AdjoinSimple.gen F t) p : F⟮t⟯) • x := by
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, aeval_eq_of_poly_lem_45]

private theorem trace_aeval_lem_3 (𝓑 : AuxNs143 F K) (l l' a : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l' * 𝓑.dual a) =
      aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l l' a) := by
  rw [𝓑.mul_eq l l', Finset.sum_mul, map_sum]
  simp_rw [mul_assoc, aeval_eq_of_poly_lem_50, map_smul, 𝓑.aux_sym_1202, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  simp

private theorem aux_lem_22893 (𝓑 : AuxNs143 F K) {P : F[X][X]} {y : K}
    (hM : AuxNs6188 P 𝓑.t y) (hm : P.Monic) (A : Fin (𝓑.m + 1) → F[X][X])
    (B : Fin (𝓑.m + 1) → F[X]) (hB : ∀ l, B l ≠ 0)
    (hAB : ∀ l, aeval 𝓑.t (B l) * 𝓑.ω l = (A l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y) :
    (matrixDef_4 P A B).det ≠ 0 ∧ ∀ a, aeval 𝓑.t (matrixDef_4 P A B).det * 𝓑.dual a =
      (∑ b, C ((matrixDef_4 P A B).adjugate b a * (∏ k, B k) *
        ∏ k ∈ Finset.univ.erase b, B k) *
        A b).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y := by
  classical
  have hinj := transcendental_iff_injective.1 hM.transcendental
  have hB0 : ∀ l, aeval 𝓑.t (B l) ≠ 0 := fun l h => hB l (hinj (by rw [h, map_zero]))
  set β : K := aeval 𝓑.t (∏ k, B k) with hβ
  have h_step_45916 : β ≠ 0 := by
    rw [hβ, map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hB0 k
  have hcol : ∀ b,
      aeval 𝓑.t (∏ k ∈ Finset.univ.erase b, B k) * aeval 𝓑.t (B b) = β := by
    intro b; rw [hβ, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
  have aux_sym_6778 : ∀ l b, aeval 𝓑.t (aux_sym_8915 P (A l * A b)) = aeval 𝓑.t (B l * B b) *
      ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) := by
    intro l b
    rw [← poly_trace_lem_2 hM hm, eval₂_mul, ← hAB, ← hAB]
    have h : aeval 𝓑.t (B l) * 𝓑.ω l * (aeval 𝓑.t (B b) * 𝓑.ω b) =
        aeval 𝓑.t (B l * B b) * (𝓑.ω l * 𝓑.ω b) := by
      simp only [map_mul]; ring
    rw [h, aeval_eq_of_poly_lem_50, map_smul, smul_eq_mul, IntermediateField.coe_mul, aeval_eq_of_poly_lem_45]
  set M : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K :=
    (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom.mapMatrix (matrixDef_4 P A B) with h_step_20107
  have h_step_14710 : ∀ l b,
      M l b = β ^ 2 * ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) := by
    intro l b
    simp only [h_step_20107, RingHom.mapMatrix_apply, Matrix.map_apply, matrixDef_4, Matrix.of_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [map_mul, map_mul, aux_sym_6778, map_mul]
    linear_combination ((aeval 𝓑.t) (∏ k ∈ Finset.univ.erase b, B k) * (aeval 𝓑.t) (B b) *
      ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K)) * hcol l +
      (β * ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K)) * hcol b
  set c : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K :=
    Matrix.of fun b a => ((𝓑.ω.repr (𝓑.dual a) b : F⟮𝓑.t⟯) : K) with hc
  have h_step_35907 : ∀ a, 𝓑.dual a = ∑ b, c b a * 𝓑.ω b := by
    intro a
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual a)]
    simp [hc, Algebra.smul_def]
  have h_step_22929 : M * c = β ^ 2 • (1 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K) := by
    ext l a
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp_rw [h_step_14710, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.dual a) : F⟮𝓑.t⟯) : K) =
        ∑ b, ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) * c b a := by
      rw [h_step_35907 a, Finset.mul_sum, map_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hs : (((𝓑.ω.repr (𝓑.dual a)) b : F⟮𝓑.t⟯) : K) * 𝓑.ω b =
          (𝓑.ω.repr (𝓑.dual a)) b • 𝓑.ω b := by
        rw [Algebra.smul_def]; rfl
      simp only [hc, Matrix.of_apply]
      rw [hs, mul_smul_comm, map_smul, smul_eq_mul]
      rw [IntermediateField.coe_mul, mul_comm]
    rw [← h1, 𝓑.aux_sym_1202]
    split_ifs <;> simp
  have aux_sym_6395 : M.det * c.det = β ^ (2 * (𝓑.m + 1)) := by
    rw [← Matrix.det_mul, h_step_22929, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      pow_mul]
  have hMdet : M.det ≠ 0 := fun h => by
    rw [h, zero_mul] at aux_sym_6395; exact pow_ne_zero _ h_step_45916 aux_sym_6395.symm
  have h_step_51243 : aeval 𝓑.t (matrixDef_4 P A B).det = M.det := by
    rw [h_step_20107, ← RingHom.map_det]; rfl
  refine ⟨fun h => hMdet (by rw [← h_step_51243, h, map_zero]), fun a => ?_⟩
  have hadj : M.det • c = β ^ 2 • M.adjugate := by
    calc M.det • c = (M.adjugate * M) * c := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = M.adjugate * (M * c) := Matrix.mul_assoc _ _ _
      _ = β ^ 2 • M.adjugate := by rw [h_step_22929, Matrix.mul_smul, Matrix.mul_one]
  have h_step_18062 : ∀ b, M.det * c b a = β ^ 2 * M.adjugate b a := fun b => by
    have h := congrFun (congrFun hadj b) a
    simpa using h
  have h_step_13733 : ∀ b, aeval 𝓑.t ((matrixDef_4 P A B).adjugate b a) = M.adjugate b a := by
    intro b; rw [h_step_20107, ← RingHom.map_adjugate]; rfl
  rw [h_step_51243, h_step_35907 a, Finset.mul_sum, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval₂_mul, eval₂_C, ← hAB b]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
  rw [← mul_assoc, h_step_18062 b, h_step_13733, ← hβ]
  linear_combination (-(M.adjugate b a * β * 𝓑.ω b)) * hcol b

private theorem aux_eq_lem_355 (𝓑 : AuxNs143 F K) {P : F[X][X]} {y : K} (hM : AuxNs6188 P 𝓑.t y)
    (hm : P.Monic) (A : Fin (𝓑.m + 1) → F[X][X]) (B : Fin (𝓑.m + 1) → F[X])
    (A' : Fin (𝓑.m + 1) → F[X][X]) (B' : Fin (𝓑.m + 1) → F[X])
    (hAB : ∀ l, aeval 𝓑.t (B l) * 𝓑.ω l = (A l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y)
    (hAB' : ∀ l, aeval 𝓑.t (B' l) * 𝓑.dual l =
      (A' l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y) (l l' a : Fin (𝓑.m + 1)) :
    B l * B l' * B' a * 𝓑.table l l' a = aux_sym_8915 P (A l * A l' * A' a) := by
  apply (transcendental_iff_injective.1 hM.transcendental)
  rw [← poly_trace_lem_2 hM hm, eval₂_mul, eval₂_mul, ← hAB, ← hAB, ← hAB']
  have h : aeval 𝓑.t (B l) * 𝓑.ω l * (aeval 𝓑.t (B l') * 𝓑.ω l') *
      (aeval 𝓑.t (B' a) * 𝓑.dual a) =
      aeval 𝓑.t (B l * B l' * B' a) * (𝓑.ω l * 𝓑.ω l' * 𝓑.dual a) := by
    simp only [map_mul]; ring
  rw [h, aeval_eq_of_poly_lem_50, map_smul, trace_aeval_lem_3, smul_eq_mul, IntermediateField.coe_mul,
    aeval_eq_of_poly_lem_45, aeval_eq_of_poly_lem_45, map_mul]

end Dual

section Main
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
variable {G : ℕ → ℕ} {g : ℕ} {H : ℝ}

private theorem poly_alg_hom_ne_zero_lem_10 (hG : aux_sym_8606 G) (hH : 0 ≤ H) {t y f : K} (h : aux_sym_96 F t y g H f) :
    ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ polyDef_203 G g 1 H A ∧ polyDef_150 G g 1 H B ∧
      aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, hAB⟩ := h
  have hg : g ≤ G^[1] g := hG.aux_sym_582 1 g
  have h1 : 1 ≤ G^[1] g := by
    rw [Function.iterate_one]; exact Nat.one_le_of_lt (hG.aux_sym_117 g)
  have h_step_48525 : (1 : ℝ) ≤ ((G^[1] g : ℕ) : ℝ) := by exact_mod_cast h1
  have h_step_6626 : H ≤ ((G^[1] g : ℕ) : ℝ) * (1 + H) := by nlinarith
  exact ⟨A, B, hB,
    ⟨hA.1.trans hg, fun i => ⟨(hA.2 i).trans hg, fun j => (h_step_17840 i j).trans h_step_6626⟩⟩,
    ⟨h_step_14542.trans hg, fun j => (h_step_4549 j).trans h_step_6626⟩, hAB⟩

private theorem of_poly_alg_hom_lem_7 (hH : 0 ≤ H) {G' : ℕ → ℕ} {k : ℕ} (hk : G^[k] g ≤ G' g)
    {t y f : K}
    {A : F[X][X]} {B : F[X]} (hB : B ≠ 0) (hA : polyDef_203 G g k H A) (h_step_12468 : polyDef_150 G g k H B)
    (hAB : aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) :
    aux_sym_96 F t y (G' g) (G' g * (1 + H)) f := by
  have hc : ((G^[k] g : ℕ) : ℝ) * (1 + H) ≤ (G' g : ℝ) * (1 + H) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)
  exact ⟨A, B, hB, ⟨hA.1.trans hk, fun i => (hA.2 i).1.trans hk⟩, h_step_12468.1.trans hk,
    fun i j => ((hA.2 i).2 j).trans hc, fun j => (h_step_12468.2 j).trans hc, hAB⟩

end Main

theorem aux_lem_23444 : auxDef_9774 := by
  intro G G' hGG' F K _ _ _ _ 𝓑 P y g H hC hM h_step_16576 aux_sym_8921 h_step_43670 hd
  have hG : aux_sym_8606 G := hGG'.1
  have hG' : ∀ k ≤ 99, G^[k] g ≤ G' g := fun k hk => (hG.up le_rfl hk).trans (hGG'.2 g)
  have h_step_24058 : 0 ≤ aux_decl_136 P :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => aux_sym_6339 _
  have h_step_8519 : 0 ≤ H := h_step_24058.trans h_step_43670
  have hPc : ∀ i j, ht ((P.coeff i).coeff j) ≤ H := by
    intro i j
    refine le_trans ?_ h_step_43670
    by_cases hi : P.coeff i = 0
    · rw [hi, coeff_zero, aux_sym_2091]; exact h_step_24058
    by_cases hj : (P.coeff i).coeff j = 0
    · rw [hj, aux_sym_2091]; exact h_step_24058
    exact le_trans (Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
      (fun j _ => aux_sym_6339 _) (mem_support_iff.mpr hj))
      (Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
        (fun i _ => Finset.sum_nonneg fun j _ => aux_sym_6339 _) (mem_support_iff.mpr hi))
  have aux_sym_1930 : 0 < P.natDegree := hM.natDegree_pos
  have hnm : P.natDegree = 𝓑.m + 1 := by
    rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hg1 : ∀ k, g ≤ G^[k] g := fun k => hG.aux_sym_582 k g
  have hm1 : 𝓑.m + 1 ≤ G^[1] g := by rw [← hnm]; exact aux_sym_8921.1.trans (hg1 1)
  refine ⟨fun b hb => ?_, fun hω => ?_⟩
  · obtain ⟨A, B, hB, hA, h_step_12468, hAB⟩ := poly_alg_hom_ne_zero_lem_10 hG h_step_8519 hb
    have aux_sym_6778 := poly_trace_lem_2 hM h_step_16576 A
    have h_step_7450 : ((Algebra.trace F⟮𝓑.t⟯ K (aeval 𝓑.t B * b) : F⟮𝓑.t⟯) : K) =
        aeval 𝓑.t B * ((Algebra.trace F⟮𝓑.t⟯ K b : F⟮𝓑.t⟯) : K) := by
      rw [aeval_eq_of_poly_lem_50, map_smul, smul_eq_mul, IntermediateField.coe_mul, aeval_eq_of_poly_lem_45]
    have h_step_53006 : (P.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr aux_sym_1930.ne'
    have hB' : polyDef_150 G g 2 H ((P.natDegree : F[X]) * B) :=
      poly_lem_54 hG h_step_8519 (aux_sym_8921.1.trans (hg1 1)) h_step_12468
    have aux_sym_3877 : polyDef_150 G g 8 H (aux_sym_8915 P A) := of_poly_coeff_lem_10 hG h_step_8519 h_step_16576 aux_sym_1930 aux_sym_8921 hPc hA
    have hA' : polyDef_203 G g 10 H (C (P.natDegree : F[X]) * A - C (aux_sym_8915 P A)) := by
      refine ⟨?_, fun i => ?_⟩
      · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (hG.up le_rfl (by norm_num)))
        · rw [natDegree_C]; exact Nat.zero_le _
      · rw [coeff_sub, coeff_C_mul, coeff_C]
        have h1 : polyDef_150 G g 9 H ((P.natDegree : F[X]) * A.coeff i) :=
          of_poly_lem_57 hG h_step_8519 (poly_lem_54 hG h_step_8519 (aux_sym_8921.1.trans (hg1 1)) (hA.2 i))
            (by norm_num)
        have h2 : polyDef_150 G g 9 H (if i = 0 then aux_sym_8915 P A else 0) := by
          split_ifs
          · exact of_poly_lem_57 hG h_step_8519 aux_sym_3877 (by norm_num)
          · exact poly_lem_143 (by positivity)
        exact of_poly_lem_136 hG h_step_8519 h1 h2
    refine of_poly_alg_hom_lem_7 h_step_8519 (hG' 10 (by norm_num)) (mul_ne_zero (Nat.cast_ne_zero.mpr aux_sym_1930.ne') hB)
      hA' (of_poly_lem_57 hG h_step_8519 hB' (by norm_num)) ?_
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at aux_sym_6778 hAB ⊢
    rw [← aux_sym_6778, ← hAB, h_step_7450, map_mul, map_natCast]
    field_simp
  · choose A B hB hA h_step_12468 hAB using fun l => poly_alg_hom_ne_zero_lem_10 (G := G) hG h_step_8519 (hω l)
    obtain ⟨aux_sym_6395, h_step_35907⟩ := aux_lem_22893 𝓑 hM h_step_16576 A B hB hAB
    have hcard : ∀ s : Finset (Fin (𝓑.m + 1)), s.card ≤ G^[1] g := fun s =>
      (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hm1)
    have hPe : ∀ l, polyDef_150 G g 4 H (∏ k ∈ Finset.univ.erase l, B k) :=
      fun l => prod_mem_of_poly_finset_lem hG h_step_8519 _ _ (hcard _) fun k _ => h_step_12468 k
    have h_step_32599 : polyDef_150 G g 4 H (∏ k, B k) := prod_mem_of_poly_finset_lem hG h_step_8519 _ _ (hcard _) fun k _ => h_step_12468 k
    have hT : ∀ l b, polyDef_150 G g 14 H (matrixDef_4 P A B l b) := by
      intro l b
      have h1 : polyDef_150 G g 6 H
          ((∏ k ∈ Finset.univ.erase l, B k) * ∏ k ∈ Finset.univ.erase b, B k) :=
        of_poly_lem_67 hG h_step_8519 (hPe l) (hPe b)
      have h2 : polyDef_150 G g 12 H (aux_sym_8915 P (A l * A b)) :=
        of_poly_coeff_lem_10 hG h_step_8519 h_step_16576 aux_sym_1930 aux_sym_8921 hPc (of_poly_lem_158 hG h_step_8519 (hA l) (hA b))
      simp only [matrixDef_4, Matrix.of_apply]
      exact of_poly_lem_67 hG h_step_8519 (of_poly_lem_57 hG h_step_8519 h1 (by norm_num)) h2
    have h_step_33381 : 𝓑.m + 1 ≤ G^[14] g := hG.up hm1 (by norm_num)
    have hdl : polyDef_150 G g 19 H (matrixDef_4 P A B).det := det_of_poly_matrix_lem_3 hG h_step_8519 _ h_step_33381 hT
    have hadj : ∀ b a, polyDef_150 G g 19 H ((matrixDef_4 P A B).adjugate b a) :=
      matrix_of_poly_lem_7 hG h_step_8519 _ h_step_33381 hT
    set A' : Fin (𝓑.m + 1) → F[X][X] := fun a => ∑ b, C ((matrixDef_4 P A B).adjugate b a *
      (∏ k, B k) * ∏ k ∈ Finset.univ.erase b, B k) * A b with h_step_29228
    have hA' : ∀ a, polyDef_203 G g 27 H (A' a) := by
      intro a
      refine sum_mem_of_poly_finset_lem_6 hG h_step_8519 _ _ (hG.up (hcard _) (by norm_num)) fun b _ => ?_
      have h1 : polyDef_150 G g 21 H ((matrixDef_4 P A B).adjugate b a * ∏ k, B k) :=
        of_poly_lem_67 hG h_step_8519 (hadj b a) (of_poly_lem_57 hG h_step_8519 h_step_32599 (by norm_num))
      have h2 : polyDef_150 G g 23 H ((matrixDef_4 P A B).adjugate b a * (∏ k, B k) *
          ∏ k ∈ Finset.univ.erase b, B k) :=
        of_poly_lem_67 hG h_step_8519 h1 (of_poly_lem_57 hG h_step_8519 (hPe b) (by norm_num))
      exact of_poly_lem_19 hG h_step_8519 h2 (of_poly_lem_93 hG h_step_8519 (hA b) (by norm_num))
    have hAB' : ∀ a, aeval 𝓑.t (matrixDef_4 P A B).det * 𝓑.dual a =
        (A' a).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y := h_step_35907
    refine ⟨fun a => of_poly_alg_hom_lem_7 h_step_8519 (hG' 27 (by norm_num)) aux_sym_6395 (hA' a)
      (of_poly_lem_57 hG h_step_8519 hdl (by norm_num)) (hAB' a), fun l l' a j => ?_⟩
    have heq := aux_eq_lem_355 𝓑 hM h_step_16576 A B A' (fun _ => (matrixDef_4 P A B).det) hAB hAB' l l' a
    have h_step_45557 : polyDef_150 G g 21 H (B l * B l') :=
      of_poly_lem_67 hG h_step_8519 (of_poly_lem_57 hG h_step_8519 (h_step_12468 l) (k' := 19) (by norm_num))
        (of_poly_lem_57 hG h_step_8519 (h_step_12468 l') (k' := 19) (by norm_num))
    have hD : polyDef_150 G g 38 H (B l * B l' * (matrixDef_4 P A B).det) :=
      of_poly_lem_57 hG h_step_8519 (of_poly_lem_67 hG h_step_8519 h_step_45557 (of_poly_lem_57 hG h_step_8519 hdl (k' := 21) (by norm_num)))
        (by norm_num)
    have h_step_46287 : polyDef_150 G g 38 H (aux_sym_8915 P (A l * A l' * A' a)) :=
      of_poly_coeff_lem_10 hG h_step_8519 h_step_16576 aux_sym_1930 aux_sym_8921 hPc (of_poly_lem_158 hG h_step_8519
        (of_poly_lem_93 hG h_step_8519 (of_poly_lem_158 hG h_step_8519 (hA l) (hA l')) (by norm_num)) (hA' a))
    have hQ : (𝓑.table l l' a).natDegree ≤ G^[38] g := by
      by_cases h0 : 𝓑.table l l' a = 0
      · rw [h0, natDegree_zero]; exact Nat.zero_le _
      · have h1 := 𝓑.poly_fld_10 l l' a h0
        have h2 : g + g ≤ G^[1] g := hG.aux_sym_266 le_rfl le_rfl
        exact hG.up (by linarith [hd l, hd l']) (by norm_num : 1 ≤ 38)
    have hq := of_poly_coeff_lem_38 hG h_step_8519 (mul_ne_zero (mul_ne_zero (hB l) (hB l')) aux_sym_6395) hD h_step_46287.2 hQ heq
    exact (hq.2 j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hG' 43 (by norm_num))
      (by linarith))

end AuxNs3019.AuxNs6255
