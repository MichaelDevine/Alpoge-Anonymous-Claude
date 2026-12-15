import Mathlib
import Proofs.PolynomialRings.BProd94

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.B.CoreArithmeticNs1136

open scoped NNReal ENNReal

noncomputable section

def deg_ne_lem {ArtinGaloisStruct252 : Type} [Fintype ArtinGaloisStruct252] (f : ArtinGaloisStruct252 →₀ ℕ) : ℕ := ∑ j, f j

theorem witt_subspace_le_lem_1044 {ArtinGaloisStruct252 : Type} [Fintype ArtinGaloisStruct252] (f g : ArtinGaloisStruct252 →₀ ℕ) : deg_ne_lem (f + g) = deg_ne_lem f + deg_ne_lem g := by
  simp [deg_ne_lem, Finset.sum_add_distrib]

def sumDef_22 {ArtinGaloisStruct252 : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → ArtinGaloisStruct252 →₀ ℕ) : ArtinGaloisStruct252 →₀ ℕ := ∑ i, χ i • b i

theorem core_arithmetic_eq_zero_lem_896 {ArtinGaloisStruct252 : Type} {r : ℕ} (b : Fin r → ArtinGaloisStruct252 →₀ ℕ) : sumDef_22 0 b = 0 := by
  simp [sumDef_22]

theorem core_arithmetic_eq_lem_15044 {ArtinGaloisStruct252 : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → ArtinGaloisStruct252 →₀ ℕ) (i : Fin r) :
    sumDef_22 (χ + Pi.single i 1) b = sumDef_22 χ b + b i := by
  simp only [sumDef_22, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

def prodDef_36 {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) : ℂ := ∏ i, lam i ^ χ i

theorem core_arithmetic_eq_lem_14698 {r : ℕ} (lam : Fin r → ℂ) : prodDef_36 lam 0 = 1 := by
  simp [prodDef_36]

theorem core_arithmetic_eq_lem_14114 {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) (i : Fin r) :
    prodDef_36 lam (χ + Pi.single i 1) = prodDef_36 lam χ * lam i := by
  simp only [prodDef_36, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

theorem combinatorics_graph_eq_lem_852 {σ : Type} [Fintype σ] (x : σ → ℂ) (a b : σ →₀ ℕ) :
    TensorLiouvilleNs66.B.prodDef_94 x (a + b) = TensorLiouvilleNs66.B.prodDef_94 x a * TensorLiouvilleNs66.B.prodDef_94 x b := by
  simp [TensorLiouvilleNs66.B.prodDef_94, pow_add, Finset.prod_mul_distrib]

theorem core_arithmetic_eq_lem_17326 {ArtinGaloisStruct252 : Type} {ℓ : ℕ} (κ : ArtinGaloisStruct252 → Fin ℓ → ℚ) (a b : ArtinGaloisStruct252 →₀ ℕ) :
    TensorLiouvilleNs66.F.ackermannBound κ (a + b) = TensorLiouvilleNs66.F.ackermannBound κ a + TensorLiouvilleNs66.F.ackermannBound κ b := by
  unfold TensorLiouvilleNs66.F.ackermannBound
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ m n => by simp [add_smul])

theorem core_arithmetic_prop_lem_1268 {ArtinGaloisStruct252 : Type} [Finite ArtinGaloisStruct252] (lt : (ArtinGaloisStruct252 →₀ ℕ) → (ArtinGaloisStruct252 →₀ ℕ) → Prop)
    [IsStrictTotalOrder (ArtinGaloisStruct252 →₀ ℕ) lt] (matrix_linear_le_lem_250 : ∀ a b c, lt a b → lt (a + c) (b + c))
    (h0 : ∀ b, b ≠ 0 → lt 0 b) : WellFounded lt := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  have hdesc : ∀ m k, lt (f (m + k + 1)) (f m) := by
    intro m k
    induction k with
    | zero => simpa using hf m
    | succ k ih => exact _root_.trans (hf (m + k + 1)) ih
  obtain ⟨m, n, hmn, hle⟩ := (wellQuasiOrdered_le (α := ArtinGaloisStruct252 →₀ ℕ)) f
  obtain ⟨d, hd⟩ := exists_add_of_le hle
  have hlt : lt (f n) (f m) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmn
    rw [hk]
    exact hdesc m k
  by_cases core_arithmetic_exists_lem_828 : d = 0
  · rw [core_arithmetic_exists_lem_828, add_zero] at hd
    rw [hd] at hlt
    exact irrefl _ hlt
  · have h1 := matrix_linear_le_lem_250 0 d (f m) (h0 d core_arithmetic_exists_lem_828)
    rw [zero_add, add_comm, ← hd] at h1
    exact irrefl _ (_root_.trans h1 hlt)

theorem ideal_eq_lem_98 {ArtinGaloisStruct252 : Type} [Finite ArtinGaloisStruct252] (E : Set (ArtinGaloisStruct252 →₀ ℕ)) :
    ∃ G : Finset (ArtinGaloisStruct252 →₀ ℕ), (∀ g ∈ G, g ∈ E) ∧ ∀ b ∈ E, ∃ g ∈ G, g ≤ b := by
  classical
  have hfin : {m | Minimal (· ∈ E) m}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain
      (fun a ha b hb hab hle => hab (le_antisymm hle (hb.2 ha.1 hle)))
  refine ⟨hfin.toFinset, fun g hg => ((hfin.mem_toFinset).1 hg).1, fun b hb => ?_⟩
  obtain ⟨g, hgb, hg⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ E) b hb
  exact ⟨g, (hfin.mem_toFinset).2 hg, hgb⟩

theorem sum_exists_lem_2 {ArtinGaloisStruct252 : Type} [Fintype ArtinGaloisStruct252] {r : ℕ} (lt : (ArtinGaloisStruct252 →₀ ℕ) → (ArtinGaloisStruct252 →₀ ℕ) → Prop)
    (hwf : WellFounded lt) (matrix_linear_le_lem_250 : ∀ a b c, lt a b → lt (a + c) (b + c))
    (E : Set (ArtinGaloisStruct252 →₀ ℕ)) (bs bs' : Fin r → ArtinGaloisStruct252 →₀ ℕ) (hgen : ∀ b ∈ E, ∃ i, bs i ≤ b)
    (hlt : ∀ i, lt (bs' i) (bs i)) (b : ArtinGaloisStruct252 →₀ ℕ) :
    ∃ (χ : Fin r → ℕ) (matrix_linear_eq_lem_4104 : ArtinGaloisStruct252 →₀ ℕ), matrix_linear_eq_lem_4104 ∉ E ∧ b + sumDef_22 χ bs' = matrix_linear_eq_lem_4104 + sumDef_22 χ bs ∧
      deg_ne_lem b ≤ deg_ne_lem matrix_linear_eq_lem_4104 + (∑ i, deg_ne_lem (bs i)) * ∑ i, χ i ∧
      ∀ (ν : ArtinGaloisStruct252 → ℂ) (lam : Fin r → ℂ), (∀ i, TensorLiouvilleNs66.B.prodDef_94 ν (bs i) = lam i * TensorLiouvilleNs66.B.prodDef_94 ν (bs' i)) →
        TensorLiouvilleNs66.B.prodDef_94 ν b = prodDef_36 lam χ * TensorLiouvilleNs66.B.prodDef_94 ν matrix_linear_eq_lem_4104 := by
  induction b using hwf.induction with
  | _ b ih =>
  by_cases hb : b ∈ E
  · obtain ⟨i, hi⟩ := hgen b hb
    obtain ⟨δ, hδ⟩ := exists_add_of_le hi
    have hc : lt (bs' i + δ) b := by
      rw [hδ]
      exact matrix_linear_le_lem_250 _ _ δ (hlt i)
    obtain ⟨χ, matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496, coreArithmeticDef_2274, IsPolyCoeffNatDegLePred6, h_step_hyp_18768⟩ := ih (bs' i + δ) hc
    refine ⟨χ + (Pi.single i 1 : Fin r → ℕ), matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496, ?_, ?_, ?_⟩
    · rw [core_arithmetic_eq_lem_15044, core_arithmetic_eq_lem_15044, hδ]
      calc bs i + δ + (sumDef_22 χ bs' + bs' i) = (bs' i + δ + sumDef_22 χ bs') + bs i := by abel
        _ = (matrix_linear_eq_lem_4104 + sumDef_22 χ bs) + bs i := by rw [coreArithmeticDef_2274]
        _ = matrix_linear_eq_lem_4104 + (sumDef_22 χ bs + bs i) := by abel
    · have e1 : deg_ne_lem b = deg_ne_lem (bs i) + deg_ne_lem δ := by rw [hδ]; exact witt_subspace_le_lem_1044 _ _
      have e2 : deg_ne_lem (bs' i + δ) = deg_ne_lem (bs' i) + deg_ne_lem δ := witt_subspace_le_lem_1044 _ _
      have matrix_linear_eq_lem_9940 : deg_ne_lem (bs i) ≤ ∑ k, deg_ne_lem (bs k) :=
        Finset.single_le_sum (f := fun k => deg_ne_lem (bs k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have matrix_linear_eq_lem_662 : ∑ k, (χ + (Pi.single i 1 : Fin r → ℕ)) k = ∑ k, χ k + 1 := by
        simp [Finset.sum_add_distrib]
      rw [matrix_linear_eq_lem_662, mul_add, mul_one]
      generalize (∑ k, deg_ne_lem (bs k)) * ∑ k, χ k = t at *
      generalize ∑ k, deg_ne_lem (bs k) = C at *
      omega
    · intro ν lam hrel
      rw [core_arithmetic_eq_lem_14114, hδ, combinatorics_graph_eq_lem_852, hrel i, mul_assoc, ← combinatorics_graph_eq_lem_852, h_step_hyp_18768 ν lam hrel]
      ring
  · refine ⟨0, b, hb, by simp [core_arithmetic_eq_zero_lem_896], by simp, fun ν lam _ => by simp [core_arithmetic_eq_lem_14698]⟩

def coreArithmeticDef_2624 {Y ArtinGaloisStruct252 : Type} [Finite ArtinGaloisStruct252] (γ : Y ⊕ ArtinGaloisStruct252 →₀ ℕ) : ArtinGaloisStruct252 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => γ (Sum.inr j))

def coreArithmeticDef_1104 {Y ArtinGaloisStruct252 : Type} [Finite Y] [Finite ArtinGaloisStruct252] {r : ℕ} (polynomial_rings_prop_of_mvpoly_poly_lem_412 : (ArtinGaloisStruct252 →₀ ℕ) → Fin r → ℕ)
    (h_step_hyp_18812 : (ArtinGaloisStruct252 →₀ ℕ) → ArtinGaloisStruct252 →₀ ℕ) (γ : Y ⊕ ArtinGaloisStruct252 →₀ ℕ) : Y ⊕ (Fin r ⊕ ArtinGaloisStruct252) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun y => γ (Sum.inl y)) (Sum.elim (polynomial_rings_prop_of_mvpoly_poly_lem_412 (coreArithmeticDef_2624 γ)) (fun j => h_step_hyp_18812 (coreArithmeticDef_2624 γ) j)))

def injCoeffDef {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  Function.extend e (fun γ => MvPowerSeries.coeff γ Φ) 0

theorem coeff_eq_of_inj_lem {σ τ : Type} {e : (σ →₀ ℕ) → (τ →₀ ℕ)} (he : Function.Injective e)
    (Φ : MvPowerSeries σ ℂ) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff (e γ) (injCoeffDef e Φ) = MvPowerSeries.coeff γ Φ := by
  rw [MvPowerSeries.coeff_apply]
  exact he.extend_apply _ _ _

theorem coeff_eq_zero_lem_144 {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ)
    (γ' : τ →₀ ℕ) (h : ¬ ∃ γ, e γ = γ') : MvPowerSeries.coeff γ' (injCoeffDef e Φ) = 0 := by
  rw [MvPowerSeries.coeff_apply]
  unfold injCoeffDef
  rw [Function.extend_apply' _ _ _ h]
  rfl

theorem core_arithmetic_eq_lem_16288 {Y ArtinGaloisStruct252 : Type} [Finite Y] [Finite ArtinGaloisStruct252] {r : ℕ} (polynomial_rings_prop_of_mvpoly_poly_lem_412 : (ArtinGaloisStruct252 →₀ ℕ) → Fin r → ℕ)
    (h_step_hyp_18812 : (ArtinGaloisStruct252 →₀ ℕ) → ArtinGaloisStruct252 →₀ ℕ) (γ : Y ⊕ ArtinGaloisStruct252 →₀ ℕ) :
    TensorLiouvilleNs66.B.polynomialRingsDef_82 (coreArithmeticDef_1104 polynomial_rings_prop_of_mvpoly_poly_lem_412 h_step_hyp_18812 γ) = h_step_hyp_18812 (coreArithmeticDef_2624 γ) := by
  ext j
  simp only [TensorLiouvilleNs66.B.polynomialRingsDef_82, Finsupp.snd_sumFinsuppEquivProdFinsupp]
  rfl


theorem inj_prop_lem_64 {Y ArtinGaloisStruct252 : Type} [Fintype Y] [Fintype ArtinGaloisStruct252] {r : ℕ} (polynomial_rings_prop_of_mvpoly_poly_lem_412 : (ArtinGaloisStruct252 →₀ ℕ) → Fin r → ℕ)
    (h_step_hyp_18812 : (ArtinGaloisStruct252 →₀ ℕ) → ArtinGaloisStruct252 →₀ ℕ) (bs bs' : Fin r → ArtinGaloisStruct252 →₀ ℕ)
    (coreArithmeticDef_2274 : ∀ b, b + sumDef_22 (polynomial_rings_prop_of_mvpoly_poly_lem_412 b) bs' = h_step_hyp_18812 b + sumDef_22 (polynomial_rings_prop_of_mvpoly_poly_lem_412 b) bs) :
    Function.Injective (coreArithmeticDef_1104 (Y := Y) polynomial_rings_prop_of_mvpoly_poly_lem_412 h_step_hyp_18812) := by
  intro h_mem_hyp_2934 h_step_hyp_49720 h
  have hY : ∀ y, h_mem_hyp_2934 (Sum.inl y) = h_step_hyp_49720 (Sum.inl y) := fun y => DFunLike.congr_fun h (Sum.inl y)
  have h_norm_hyp_100 : polynomial_rings_prop_of_mvpoly_poly_lem_412 (coreArithmeticDef_2624 h_mem_hyp_2934) = polynomial_rings_prop_of_mvpoly_poly_lem_412 (coreArithmeticDef_2624 h_step_hyp_49720) :=
    funext fun i => DFunLike.congr_fun h (Sum.inr (Sum.inl i))
  have polynomial_rings_eq_lem_496 : h_step_hyp_18812 (coreArithmeticDef_2624 h_mem_hyp_2934) = h_step_hyp_18812 (coreArithmeticDef_2624 h_step_hyp_49720) :=
    Finsupp.ext fun j => DFunLike.congr_fun h (Sum.inr (Sum.inr j))
  have h_eq_hyp_2426 : coreArithmeticDef_2624 h_mem_hyp_2934 = coreArithmeticDef_2624 h_step_hyp_49720 := by
    have h1 := coreArithmeticDef_2274 (coreArithmeticDef_2624 h_mem_hyp_2934)
    have h2 := coreArithmeticDef_2274 (coreArithmeticDef_2624 h_step_hyp_49720)
    rw [h_norm_hyp_100, polynomial_rings_eq_lem_496, ← h2] at h1
    exact add_right_cancel h1
  ext k
  rcases k with y | j
  · exact hY y
  · exact DFunLike.congr_fun h_eq_hyp_2426 j

theorem prod_eq_lem_482 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    TensorLiouvilleNs66.B.wt ρ α = ((∏ i, ρ i ^ α i : ℝ≥0) : ℝ≥0∞) := by
  simp [TensorLiouvilleNs66.B.wt]

theorem core_arithmetic_le_lem_4040 {Y ArtinGaloisStruct252 : Type} [Fintype Y] [Fintype ArtinGaloisStruct252] {r : ℕ} (polynomial_rings_prop_of_mvpoly_poly_lem_412 : (ArtinGaloisStruct252 →₀ ℕ) → Fin r → ℕ)
    (h_step_hyp_18812 : (ArtinGaloisStruct252 →₀ ℕ) → ArtinGaloisStruct252 →₀ ℕ) (C : ℕ)
    (IsPolyCoeffNatDegLePred6 : ∀ b, deg_ne_lem b ≤ deg_ne_lem (h_step_hyp_18812 b) + C * ∑ i, polynomial_rings_prop_of_mvpoly_poly_lem_412 b i)
    (IsCoreArithmeticExistsPred468 : Y ⊕ ArtinGaloisStruct252 → ℝ≥0) (s : ℝ≥0) (hs1 : s ≤ 1) (hs : ∀ k, s ≤ IsCoreArithmeticExistsPred468 k) (γ : Y ⊕ ArtinGaloisStruct252 →₀ ℕ) :
    TensorLiouvilleNs66.B.wt (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : ArtinGaloisStruct252 => s)))
      (coreArithmeticDef_1104 polynomial_rings_prop_of_mvpoly_poly_lem_412 h_step_hyp_18812 γ) ≤ TensorLiouvilleNs66.B.wt IsCoreArithmeticExistsPred468 γ := by
  rw [prod_eq_lem_482, prod_eq_lem_482, ENNReal.coe_le_coe]
  have hd := IsPolyCoeffNatDegLePred6 (coreArithmeticDef_2624 γ)
  have e1 : (∏ k, (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : ArtinGaloisStruct252 => s)) k)
      ^ (coreArithmeticDef_1104 polynomial_rings_prop_of_mvpoly_poly_lem_412 h_step_hyp_18812 γ k)) =
      s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, polynomial_rings_prop_of_mvpoly_poly_lem_412 (coreArithmeticDef_2624 γ) i + deg_ne_lem (h_step_hyp_18812 (coreArithmeticDef_2624 γ)))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      pow_add, pow_add, pow_mul]
    rfl
  have e2 : (∏ k, s ^ γ k) = s ^ (∑ a, γ (Sum.inl a) + deg_ne_lem (coreArithmeticDef_2624 γ)) := by
    rw [Finset.prod_pow_eq_pow_sum, Fintype.sum_sum_type]
    rfl
  rw [e1]
  calc s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, polynomial_rings_prop_of_mvpoly_poly_lem_412 (coreArithmeticDef_2624 γ) i + deg_ne_lem (h_step_hyp_18812 (coreArithmeticDef_2624 γ))))
      ≤ s ^ (∑ a, γ (Sum.inl a) + deg_ne_lem (coreArithmeticDef_2624 γ)) :=
        pow_le_pow_of_le_one (zero_le) hs1 (by omega)
    _ = ∏ k, s ^ γ k := e2.symm
    _ ≤ ∏ k, IsCoreArithmeticExistsPred468 k ^ γ k :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le) (fun k _ => pow_le_pow_left₀ (zero_le) (hs k) _)

theorem core_arithmetic_eq_lem_24684 {Y ArtinGaloisStruct252 : Type} [Fintype Y] [Fintype ArtinGaloisStruct252] {r : ℕ} (polynomial_rings_prop_of_mvpoly_poly_lem_412 : (ArtinGaloisStruct252 →₀ ℕ) → Fin r → ℕ)
    (h_step_hyp_18812 : (ArtinGaloisStruct252 →₀ ℕ) → ArtinGaloisStruct252 →₀ ℕ) (y : Y → ℂ) (lam : Fin r → ℂ) (ν : ArtinGaloisStruct252 → ℂ) (γ : Y ⊕ ArtinGaloisStruct252 →₀ ℕ)
    (hm : TensorLiouvilleNs66.B.prodDef_94 ν (coreArithmeticDef_2624 γ) = prodDef_36 lam (polynomial_rings_prop_of_mvpoly_poly_lem_412 (coreArithmeticDef_2624 γ)) * TensorLiouvilleNs66.B.prodDef_94 ν (h_step_hyp_18812 (coreArithmeticDef_2624 γ))) :
    TensorLiouvilleNs66.B.prodDef_94 (Sum.elim y (Sum.elim lam ν)) (coreArithmeticDef_1104 polynomial_rings_prop_of_mvpoly_poly_lem_412 h_step_hyp_18812 γ) = TensorLiouvilleNs66.B.prodDef_94 (Sum.elim y ν) γ := by
  have h1 : TensorLiouvilleNs66.B.prodDef_94 (Sum.elim y ν) γ = (∏ a, y a ^ γ (Sum.inl a)) * TensorLiouvilleNs66.B.prodDef_94 ν (coreArithmeticDef_2624 γ) := by
    simp only [TensorLiouvilleNs66.B.prodDef_94, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]; rfl
  have h2 : TensorLiouvilleNs66.B.prodDef_94 (Sum.elim y (Sum.elim lam ν)) (coreArithmeticDef_1104 polynomial_rings_prop_of_mvpoly_poly_lem_412 h_step_hyp_18812 γ) =
      (∏ a, y a ^ γ (Sum.inl a)) * (prodDef_36 lam (polynomial_rings_prop_of_mvpoly_poly_lem_412 (coreArithmeticDef_2624 γ)) * TensorLiouvilleNs66.B.prodDef_94 ν (h_step_hyp_18812 (coreArithmeticDef_2624 γ))) := by
    simp only [TensorLiouvilleNs66.B.prodDef_94, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prodDef_36]; rfl
  rw [h1, h2, hm]

theorem prod_le_lem_250 {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ≥0) (k : ι) :
    ∏ i, min 1 (ρ i) ≤ ρ k := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hp : ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _)
  calc min 1 (ρ k) * ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ min 1 (ρ k) * 1 := by gcongr
    _ ≤ ρ k := by rw [mul_one]; exact min_le_right _ _

end

end TensorLiouvilleNs66.B.CoreArithmeticNs1136

namespace TensorLiouvilleNs66.B

open scoped NNReal ENNReal

theorem core_arithmetic_eq_lem_10384 : TensorLiouvilleNs66.B.MatrixLinearNs1398 := by
  intro Y ArtinGaloisStruct252 _ _ ℓ lt hlt matrix_linear_le_lem_250 h0 κ
  have := hlt
  classical
  have hwf := CoreArithmeticNs1136.core_arithmetic_prop_lem_1268 lt matrix_linear_le_lem_250 h0
  let E : Set (ArtinGaloisStruct252 →₀ ℕ) := {b | ∃ b', lt b' b ∧ TensorLiouvilleNs66.F.ackermannBound κ b' = TensorLiouvilleNs66.F.ackermannBound κ b}
  obtain ⟨G, hGE, hG⟩ := CoreArithmeticNs1136.ideal_eq_lem_98 E
  let bs : Fin G.card → ArtinGaloisStruct252 →₀ ℕ := fun i => (G.equivFin.symm i : ArtinGaloisStruct252 →₀ ℕ)
  have h_exists_hyp_106 : ∀ i, ∃ b', lt b' (bs i) ∧ TensorLiouvilleNs66.F.ackermannBound κ b' = TensorLiouvilleNs66.F.ackermannBound κ (bs i) :=
    fun i => hGE _ (G.equivFin.symm i).2
  choose bs' h_step_hyp_30472 using h_exists_hyp_106
  have hgen : ∀ b ∈ E, ∃ i, bs i ≤ b := by
    intro b hb
    obtain ⟨g, hg, hgb⟩ := hG b hb
    exact ⟨G.equivFin ⟨g, hg⟩, by simpa [bs] using hgb⟩
  have hdist : ∀ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406, mvpoly_poly_eq_lem_1986 ∉ E → polynomial_rings_eq_lem_4406 ∉ E → TensorLiouvilleNs66.F.ackermannBound κ mvpoly_poly_eq_lem_1986 = TensorLiouvilleNs66.F.ackermannBound κ polynomial_rings_eq_lem_4406 → mvpoly_poly_eq_lem_1986 = polynomial_rings_eq_lem_4406 := by
    intro mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 h1 h2 hk
    refine Std.Trichotomous.trichotomous (r := lt) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 ?_ ?_
    · intro h
      apply h2
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨mvpoly_poly_eq_lem_1986, h, hk⟩
    · intro h
      apply h1
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨polynomial_rings_eq_lem_4406, h, hk.symm⟩
  refine ⟨G.card, bs, bs', fun i => ⟨(h_step_hyp_30472 i).1, (h_step_hyp_30472 i).2.symm⟩, ?_⟩
  intro Φ hΦ
  choose polynomial_rings_prop_of_mvpoly_poly_lem_412 h_step_hyp_18812 h_step_hyp_29126 coreArithmeticDef_2274 IsPolyCoeffNatDegLePred6 h_step_hyp_18768 using
    CoreArithmeticNs1136.sum_exists_lem_2 lt hwf matrix_linear_le_lem_250 E bs bs' hgen (fun i => (h_step_hyp_30472 i).1)
  have he : Function.Injective (CoreArithmeticNs1136.coreArithmeticDef_1104 (Y := Y) polynomial_rings_prop_of_mvpoly_poly_lem_412 h_step_hyp_18812) := CoreArithmeticNs1136.inj_prop_lem_64 polynomial_rings_prop_of_mvpoly_poly_lem_412 h_step_hyp_18812 bs bs' coreArithmeticDef_2274
  have hr : ∀ h_step_hyp_36504, MvPowerSeries.coeff h_step_hyp_36504 (CoreArithmeticNs1136.injCoeffDef (CoreArithmeticNs1136.coreArithmeticDef_1104 (Y := Y) polynomial_rings_prop_of_mvpoly_poly_lem_412 h_step_hyp_18812) Φ) ≠ 0 →
      ∃ a, CoreArithmeticNs1136.coreArithmeticDef_1104 (Y := Y) polynomial_rings_prop_of_mvpoly_poly_lem_412 h_step_hyp_18812 a = h_step_hyp_36504 := by
    intro h_step_hyp_36504 h
    by_contra hn
    exact h (CoreArithmeticNs1136.coeff_eq_zero_lem_144 _ Φ h_step_hyp_36504 hn)
  refine ⟨CoreArithmeticNs1136.injCoeffDef (CoreArithmeticNs1136.coreArithmeticDef_1104 (Y := Y) polynomial_rings_prop_of_mvpoly_poly_lem_412 h_step_hyp_18812) Φ, ?_, ?_, ?_⟩
  · rw [TensorLiouvilleNs66.B.IsAbsExistsPred254, Set.mem_ofPred_eq] at hΦ ⊢
    obtain ⟨IsCoreArithmeticExistsPred468, hpos, hfin⟩ := hΦ
    obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ≥0, 0 < s ∧ s ≤ 1 ∧ ∀ k, s ≤ IsCoreArithmeticExistsPred468 k :=
      ⟨_, Finset.prod_pos (fun k _ => lt_min one_pos (hpos k)),
        Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _),
        CoreArithmeticNs1136.prod_le_lem_250 IsCoreArithmeticExistsPred468⟩
    refine ⟨Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin G.card => s ^ (∑ i, CoreArithmeticNs1136.deg_ne_lem (bs i)))
      (fun _ : ArtinGaloisStruct252 => s)), ?_, ?_⟩
    · intro k
      rcases k with y | i | j
      · exact hs0
      · exact pow_pos hs0 _
      · exact hs0
    · refine lt_of_le_of_lt ?_ hfin
      unfold TensorLiouvilleNs66.B.coeffNormSumDef_2
      rw [← he.tsum_eq]
      · refine ENNReal.tsum_le_tsum fun γ => ?_
        rw [CoreArithmeticNs1136.coeff_eq_of_inj_lem he]
        have hw := CoreArithmeticNs1136.core_arithmetic_le_lem_4040 polynomial_rings_prop_of_mvpoly_poly_lem_412 h_step_hyp_18812 _ IsPolyCoeffNatDegLePred6 IsCoreArithmeticExistsPred468 s hs1 hs γ
        gcongr
      · intro γ' hγ'
        by_contra hn
        apply hγ'
        simp [CoreArithmeticNs1136.coeff_eq_zero_lem_144 _ Φ γ' hn]
  · intro γ γ' h1 h2 hk
    obtain ⟨a, rfl⟩ := hr γ h1
    obtain ⟨a', rfl⟩ := hr γ' h2
    rw [CoreArithmeticNs1136.core_arithmetic_eq_lem_16288, CoreArithmeticNs1136.core_arithmetic_eq_lem_16288] at hk ⊢
    exact hdist _ _ (h_step_hyp_29126 _) (h_step_hyp_29126 _) hk
  · refine ⟨1, one_pos, le_rfl, 0, ?_⟩
    intro y lam ν _ _ _ hrel
    unfold TensorLiouvilleNs66.B.ev TensorLiouvilleNs66.B.polynomialRingsDef_784
    rw [← he.tsum_eq]
    · refine tsum_congr fun γ => ?_
      rw [CoreArithmeticNs1136.coeff_eq_of_inj_lem he, CoreArithmeticNs1136.core_arithmetic_eq_lem_24684 polynomial_rings_prop_of_mvpoly_poly_lem_412 h_step_hyp_18812 y lam ν γ (h_step_hyp_18768 _ ν lam hrel)]
    · intro γ' hγ'
      by_contra hn
      apply hγ'
      simp [CoreArithmeticNs1136.coeff_eq_zero_lem_144 _ Φ γ' hn]

end TensorLiouvilleNs66.B
