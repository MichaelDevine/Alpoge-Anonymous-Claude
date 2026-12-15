module
public import Proofs.MatrixLinear.CorollariesMatrixDetZmodPart4
public import Proofs.CoreArithmetic.CorollariesDetEqMatrixPart3
public import Proofs.MatrixLinear.CorollariesZmodEqZeroPart2
public import Proofs.MatrixLinear.CorollariesExpLt16Part2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart42
public import Proofs.MatrixLinear.CorollariesMatrixLinearLePart4

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : matrixZmodDef_32 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : matrixZmodDef_32 p}

private theorem matrix_det_zmod_eq_lem_10 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).det = 1
  rw [← RingHom.map_det, g.2, map_one]

private theorem det_zmod_eq_lem_2 (g : SL(2, ℤ)) (hψ : ψ.det = t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := by
  rw [Matrix.det_mul, matrix_det_zmod_eq_lem_10, one_mul, hψ]

private theorem det_zmod_eq_lem_4 (g : SL(2, ℤ)) (hψ : ψ.det = t) :
    (ψ * g.1.map ((↑) : ℤ → ZMod p)).det = t := by
  rw [Matrix.det_mul, matrix_det_zmod_eq_lem_10, mul_one, hψ]

private theorem zmod_eq_lem_778 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  change (Int.castRingHom (ZMod p)).mapMatrix g.1 * (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1 = 1
  rw [← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, map_one]

private theorem zmod_eq_lem_678 (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).adjugate = (g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).adjugate =
    (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1
  rw [← RingHom.map_adjugate, Matrix.SpecialLinearGroup.coe_inv]

private theorem det_exp_prime_eq_lem (hψ : ψ.det = t) : ψ.adjugate.det = t := by
  rw [Matrix.det_adjugate, Fintype.card_fin, hψ]
  norm_num

omit [Fact p.Prime] in
private theorem has_sum_sum_eq_lem_12 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, PolynomialRingsNs2194 p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (w : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun l => (∑ i, ∑ i', M i i' * w i * β i' l) * qParam p τ ^ l)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * w i * b i' τ) := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i').2 τ).mul_left (M i i' * w i)
  convert h using 1
  · funext l
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem has_sum_sum_eq_lem_2 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, PolynomialRingsNs2194 p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (v : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun k => (∑ i, ∑ i', M i i' * β i k * v i') * qParam p τ ^ k)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * b i τ * v i') := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i).2 τ).mul_left (M i i' * v i')
  convert h using 1
  · funext k
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem sum_eq_lem_222 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, PolynomialRingsNs2194 p A (b i) (β i)) {M M' : Fin r → Fin r → ℂ}
    (h : ∀ k l, ∑ i, ∑ i', M i i' * β i k * β i' l = ∑ i, ∑ i', M' i i' * β i k * β i' l)
    (τ₁ τ₂ : ℍ) :
    ∑ i, ∑ i', M i i' * b i τ₁ * b i' τ₂ = ∑ i, ∑ i', M' i i' * b i τ₁ * b i' τ₂ := by
  have artin_galois_le_lem_3434 : ∀ k, ∑ i, ∑ i', M i i' * β i k * b i' τ₂ = ∑ i, ∑ i', M' i i' * β i k * b i' τ₂ := by
    intro k
    have h1 := has_sum_sum_eq_lem_12 hb M (fun i => β i k) τ₂
    have h2 := has_sum_sum_eq_lem_12 hb M' (fun i => β i k) τ₂
    simp only [h k] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
  have h1 := has_sum_sum_eq_lem_2 hb M (fun i' => b i' τ₂) τ₁
  have h2 := has_sum_sum_eq_lem_2 hb M' (fun i' => b i' τ₂) τ₁
  simp only [artin_galois_le_lem_3434] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)

private theorem matrix_linear_eq_lem_9036 (e : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) = e := by
  ext i
  fin_cases i <;> simp

private theorem zmod_ne_zero_lem_114 (σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p) :
    ∃ s : ZMod p, s ≠ 0 ∧ σ (zmodPrimeDef_14 p) = zmodPrimeDef_14 p ^ s.val := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hζ : ((zmodPrimeDef_14 p : matrixZmodPrimeDef p) : ℂ) = ZMod.stdAddChar (1 : ZMod p) := rfl
  have deriv_coeff_nat_deg_le_lem_6 : ∀ l : ℕ, ((zmodPrimeDef_14 p : matrixZmodPrimeDef p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [hζ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  have hprim : IsPrimitiveRoot ((zmodPrimeDef_14 p : matrixZmodPrimeDef p) : ℂ) p := by
    refine ⟨by rw [deriv_coeff_nat_deg_le_lem_6, ZMod.natCast_self, AddChar.map_zero_eq_one], fun l hl => ?_⟩
    rw [deriv_coeff_nat_deg_le_lem_6, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).mp (ZMod.injective_stdAddChar hl)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : zmodPrimeDef_14 p ^ p = 1 := Subtype.ext (by push_cast; exact hprim.pow_eq_one)
  have h_le_hyp_3124 : ((σ (zmodPrimeDef_14 p) : matrixZmodPrimeDef p) : ℂ) ^ p = 1 := by
    have h1 : σ (zmodPrimeDef_14 p) ^ p = 1 := by rw [← map_pow, witt_subspace_prop_of_mvpoly_poly_lem_138, map_one]
    exact_mod_cast congrArg (fun x : matrixZmodPrimeDef p => (x : ℂ)) h1
  obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one h_le_hyp_3124
  have zmodDef_48 : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt hi
  refine ⟨(i : ZMod p), fun h0 => ?_, ?_⟩
  · have matrix_linear_eq_zero_lem_1390 : i = 0 := by rw [← zmodDef_48, h0, ZMod.val_zero]
    subst matrix_linear_eq_zero_lem_1390
    have h1 : σ (zmodPrimeDef_14 p)     = σ 1 := by
      refine Subtype.ext ?_
      rw [map_one, ← hi', pow_zero]
      rfl
    have h2 := σ.injective h1
    have h3 : ZMod.stdAddChar   (1 : ZMod p) = ZMod.stdAddChar (0 : ZMod p) := by
      rw [AddChar.map_zero_eq_one, ← hζ, h2]
      rfl
    exact one_ne_zero (ZMod.injective_stdAddChar h3)
  · refine Subtype.ext ?_
    rw [zmodDef_48]
    push_cast
    exact hi'.symm

theorem CoreArithmeticNs3226.matrix_linear_exists_lem_1446 (hF : IsMatrixPrimeSumExistsPred) (H : CoreArithmeticNs3226 t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) :
    ∃ A r b β n m R, ComplexAnalyticNs148 c m₀ N₀ t A r b β n m R := by
  classical
  have h_step_hyp_51394 : (!![1, 0; 0, t] : matrixZmodDef_32 p).det = t := by simp [Matrix.det_fin_two_of]
  set A : ℕ := (combinatoricsGraphDef_288 0 c !![1, 0; 0, t] m₀ N₀).toNat with h_step_hyp_60346
  have hA : ∀ ψ : matrixZmodDef_32 p, ψ.det = t → ∀ k, combinatoricsGraphDef_288 k c ψ m₀ N₀ ≤ A := fun ψ hψ k =>
    (H.core_arithmetic_eq_of_det_lem_42 hF hp ht hψ h_step_hyp_51394 k 0).le.trans (Int.self_le_toNat _)
  have hN : 10 ^ 7 ≤ N₀ := H.1
  have val_fld_5760 : A ≤ 1980 * p * N₀ := by
    have h := H.matrix_linear_le_of_det_lem hF hp ht h_step_hyp_51394 0
    exact Int.toNat_le.mpr (by exact_mod_cast h)
  have h_step_hyp_59630 : A ≤ 10 ^ 8 * p * (N₀ / 50000) :=
    calc A ≤ p * (1980 * N₀) := val_fld_5760.trans_eq (by ring)
      _ ≤ p * (10 ^ 8 * (N₀ / 50000)) := Nat.mul_le_mul_left p (by omega)
      _ = 10 ^ 8 * p * (N₀ / 50000) := by ring
  obtain ⟨norm_le_lem_972, S, K, r, e, n, m, R, hn, hT⟩ := H.det_eq_lem_298 hF hp ht hA
  obtain ⟨G, hG, -⟩ := H.det_eq_of_zmod_lem ht hA
  have h_step_hyp_28838 : ∀ ψ : matrixZmodDef_32 p, ψ.det = t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      norm_le_lem_972 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) = norm_le_lem_972 ψ k τ := by
    intro ψ hψ g k τ
    have h := (hT ψ hψ).2.2.1 g k τ
    rw [H.zmod_eq_of_det_lem_4 hF hp ht hψ g, sub_self] at h
    rw [h]
    split_ifs with hk
    · exact absurd hk (not_lt.mpr (Int.natCast_nonneg k))
    · simp
  have supp_deg_mem_lem : ∀ ψ : matrixZmodDef_32 p, ψ.det = t → ∀ (g : SL(2, ℤ)) k τ,
      norm_le_lem_972 ψ k (g • τ) = norm_le_lem_972 ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) k τ := by
    intro ψ hψ g k τ
    have h := h_step_hyp_28838 _ (det_zmod_eq_lem_2 g⁻¹ hψ) g k τ
    rwa [← Matrix.mul_assoc, zmod_eq_lem_778, Matrix.one_mul] at h
  let b : Fin r → ℍ → ℂ := fun i => norm_le_lem_972 (e i).1.1 (e i).2
  let β : Fin r → ℕ → matrixZmodPrimeDef p := fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1)
  have hb : ∀ i, PolynomialRingsNs2194 p A (b i) fun j => (β i j : ℂ) := fun i => (hT _ (e i).1.2).2.1 _
  have hm : ∀ ψ : matrixZmodDef_32 p, ψ.det = t → ∀ k l, ∑ i, ∑ i', m ψ i i' * β i k * β i' l =
      n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) :=
    fun ψ hψ => (hT ψ hψ).2.2.2.2.1
  refine ⟨A, r, b, β, n, m, R,
    { pos := ⟨by omega, hn⟩
      pole := h_step_hyp_59630
      expansion := hb
      prop_fld_472 := ?_
      level := ?_
      tensor := fun ψ τ₁ τ₂ hψ => (hT ψ hψ).2.2.2.2.2.1 τ₁ τ₂
      twist := ?_
      convex_measure_eq_of_cont_lem_46 := ?_
      matrix_linear_le_of_mvpoly_poly_lem_2 := ?_
      agree := fun ψ hψ => (hT ψ hψ).2.2.2.2.2.2.2.2
      matrix_linear_eq_lem_7640 := fun ψ hψ => by rw [H.core_arithmetic_eq_of_det_lem_42 hF hp ht hψ h_step_hyp_51394 0 0]
      shape := fun ψ hψ => ⟨G ψ, fun x => by
        rw [hm ψ hψ, matrix_linear_eq_lem_9036, CoreArithmeticNs978.convex_measure_mem_lem_14 (hT ψ hψ).1 (hG ψ hψ),
          mul_comm (G ψ)]⟩ }⟩
  ·
    intro g i
    refine ⟨e.symm (⟨(g⁻¹).1.map ((↑) : ℤ → ZMod p) * (e i).1.1, det_zmod_eq_lem_2 g⁻¹ (e i).1.2⟩,
      (e i).2), fun τ => ?_⟩
    simp only [b, Equiv.apply_symm_apply]
    exact supp_deg_mem_lem _ (e i).1.2 g _ τ
  ·
    intro g i hg τ
    have h := h_step_hyp_28838 _ (e i).1.2 g (e i).2 τ
    rwa [hg, Matrix.one_mul] at h
  ·
    intro σ
    obtain ⟨s, hs, hσ⟩ := zmod_ne_zero_lem_114 σ
    let D : matrixZmodDef_32 p → matrixZmodDef_32 p := fun ψ => !![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]
    let D' : matrixZmodDef_32 p → matrixZmodDef_32 p := fun ψ => !![1, 0; 0, s] * ψ * !![1, 0; 0, s⁻¹]
    have hd₁ : (!![1, 0; 0, s⁻¹] : matrixZmodDef_32 p) * !![1, 0; 0, s] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have hd₂ : (!![1, 0; 0, s] : matrixZmodDef_32 p) * !![1, 0; 0, s⁻¹] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have h_step_hyp_49990 : ∀ ψ : matrixZmodDef_32 p, (D ψ).det = ψ.det := by
      intro ψ
      simp only [D, Matrix.det_mul, Matrix.det_fin_two_of]
      field_simp
      ring
    have h_step_hyp_39656 : ∀ ψ : matrixZmodDef_32 p, (D' ψ).det = ψ.det := by
      intro ψ
      simp only [D', Matrix.det_mul, Matrix.det_fin_two_of]
      field_simp
      ring
    have h_step_hyp_45000 : ∀ ψ, D (D' ψ) = ψ := by
      intro ψ
      have h : D (D' ψ) =
          (!![1, 0; 0, s⁻¹] * !![1, 0; 0, s]) * ψ * (!![1, 0; 0, s⁻¹] * !![1, 0; 0, s]) := by
        simp only [D, D', Matrix.mul_assoc]
      rw [h, hd₁, Matrix.one_mul, Matrix.mul_one]
    have h_step_hyp_11938 : ∀ ψ, D' (D ψ) = ψ := by
      intro ψ
      have h : D' (D ψ) =
          (!![1, 0; 0, s] * !![1, 0; 0, s⁻¹]) * ψ * (!![1, 0; 0, s] * !![1, 0; 0, s⁻¹]) := by
        simp only [D, D', Matrix.mul_assoc]
      rw [h, hd₂, Matrix.one_mul, Matrix.mul_one]
    let absDef_436 : {ψ : matrixZmodDef_32 p // ψ.det = t} × Fin (K + 1) ≃
        {ψ : matrixZmodDef_32 p // ψ.det = t} × Fin (K + 1) :=
      { toFun := fun x => (⟨D x.1.1, (h_step_hyp_49990 _).trans x.1.2⟩, x.2)
        invFun := fun x => (⟨D' x.1.1, (h_step_hyp_39656 _).trans x.1.2⟩, x.2)
        left_inv := fun x => Prod.ext (Subtype.ext (h_step_hyp_11938 _)) rfl
        right_inv := fun x => Prod.ext (Subtype.ext (h_step_hyp_45000 _)) rfl }
    let u : Equiv.Perm (Fin r) := (e.trans absDef_436).trans e.symm
    have hu : ∀ i, e (u i) = absDef_436 (e i) := fun i => by simp [u]
    have h_step_hyp_18782 : ∀ i k, σ (β i k) = β (u i) k := by
      intro i k
      have mvpoly_poly_coeff_eq_lem_106 := H.matrix_linear_eq_of_det_zmod_lem_6 ht (e i).1.2 σ hs hσ (hT _ (e i).1.2).1
        (hT _ ((h_step_hyp_49990 _).trans (e i).1.2)).1
      simp only [β, hu]
      have h :=
        congrArg (MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)) mvpoly_poly_coeff_eq_lem_106
      rw [MvPowerSeries.coeff_map] at h
      exact h
    refine ⟨u, h_step_hyp_18782, fun ψ hψ => ⟨D ψ, (h_step_hyp_49990 ψ).trans hψ, fun τ₁ τ₂ => ?_⟩⟩
    have h_det_eq_hyp_20 : (D ψ).det = t := (h_step_hyp_49990 ψ).trans hψ
    have mvpoly_poly_coeff_eq_lem_106 := H.matrix_linear_eq_of_det_zmod_lem_6 ht hψ σ hs hσ (hT ψ hψ).1 (hT _ h_det_eq_hyp_20).1
    rw [(hT _ h_det_eq_hyp_20).2.2.2.2.2.1 τ₁ τ₂]
    have core_arithmetic_eq_of_has_deriv_lem_2 : ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂ =
        ∑ j, ∑ j', (σ (m ψ (u.symm j) (u.symm j')) : ℂ) * b j τ₁ * b j' τ₂ :=
      Fintype.sum_equiv u _ _ fun i => Fintype.sum_equiv u _ _ fun i' => by simp
    rw [core_arithmetic_eq_of_has_deriv_lem_2]
    refine sum_eq_lem_222 hb (fun k l => ?_) τ₁ τ₂
    have key : ∑ j, ∑ j', σ (m ψ (u.symm j) (u.symm j')) * β j k * β j' l =
        n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S (D ψ)) := by
      have h1 : ∑ j, ∑ j', σ (m ψ (u.symm j) (u.symm j')) * β j k * β j' l =
          σ (∑ i, ∑ i', m ψ i i' * β i k * β i' l) := by
        rw [map_sum]
        symm
        refine Fintype.sum_equiv u _ _ fun i => ?_
        rw [map_sum]
        refine Fintype.sum_equiv u _ _ fun i' => ?_
        simp only [Equiv.symm_apply_apply, map_mul, h_step_hyp_18782]
      rw [h1, hm ψ hψ, map_mul, map_natCast]
      congr 1
      have h := congrArg (MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l)) mvpoly_poly_coeff_eq_lem_106
      rw [MvPowerSeries.coeff_map] at h
      exact h
    have h2 := congrArg (fun x : matrixZmodPrimeDef p => (x : ℂ)) key
    have h3 := congrArg (fun x : matrixZmodPrimeDef p => (x : ℂ)) (hm _ h_det_eq_hyp_20 k l)
    push_cast at h2 h3
    rw [h3, ← h2]
  ·
    intro ψ g₁ g₂ τ₁ τ₂ hψ
    have h_step_hyp_18654 : ψ.adjugate.det = t := det_exp_prime_eq_lem hψ
    constructor
    · have h1 := (hT _ (det_zmod_eq_lem_2 g₂ hψ)).2.2.2.2.2.2.1 τ₁ (g₂ • τ₂)
      have h2 := (hT ψ hψ).2.2.2.2.2.2.1 τ₁ τ₂
      simp only [h_step_hyp_28838 ψ hψ g₂] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
    · have h1 := (hT ψ hψ).2.2.2.2.2.2.2.1 (g₁ • τ₁) τ₂
      have h2 := (hT _ (det_zmod_eq_lem_4 g₁ hψ)).2.2.2.2.2.2.2.1 τ₁ τ₂
      have hadj : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).adjugate =
          (g₁⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ.adjugate := by
        rw [Matrix.adjugate_mul_distrib, zmod_eq_lem_678]
      simp only [supp_deg_mem_lem _ h_step_hyp_18654 g₁, ← hadj] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
  ·
    intro ψ s hψ hs
    obtain ⟨G₂, hG₂⟩ := H.prod_mem_of_det_zmod_lem hψ s hs
    have h_step_hyp_57512 : S ψ = combinatoricsGraphDef_574 c ψ m₀ * G ψ := CoreArithmeticNs978.convex_measure_mem_lem_14 (hT ψ hψ).1 (hG ψ hψ)
    refine ⟨zmodPrimeDef_14 p, G ψ * G₂, rfl, fun x => ?_⟩
    rw [hm ψ hψ, matrix_linear_eq_lem_9036, h_step_hyp_57512, hG₂]
    congr 2
    ring

end Corollaries
