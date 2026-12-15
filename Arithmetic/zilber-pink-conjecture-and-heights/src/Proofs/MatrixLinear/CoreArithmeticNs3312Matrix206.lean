import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428TensorLiouvilleNs46
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def matrixDef_206 (R : Type) [Field R] : MatrixLinearNs2262 g r R →ₗ[R] MatrixLinearNs2262 g r R →ₗ[R] MatrixLinearNs1734 r R := LinearMap.mk₂ R matrixLinearDef_962
  (fun a b c => by simp only [matrixLinearDef_962, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [matrixLinearDef_962, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [matrixLinearDef_962, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [matrixLinearDef_962, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem matrix_linear_eq_lem_12076 {R : Type} [Field R] (x y : MatrixLinearNs2262 g r R) : matrixDef_206 R x y = matrixLinearDef_962 x y := rfl
theorem matrix_linear_eq_zero_lem_84 {R : Type} [Field R] (x y : MatrixLinearNs2262 g r R) : matrixLinearDef_962 x y = -matrixLinearDef_962 y x := (neg_sub _ _).symm
theorem matrix_linear_eq_zero_lem_718 {R : Type} [Field R] (x : MatrixLinearNs2262 g r R) : matrixLinearDef_962 x x = 0 := sub_self _
theorem matrix_eq_lem_660 (R : Type) [CommRing R] (γ δ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 R (γ * δ) = complexAnalyticDef_30 R γ * complexAnalyticDef_30 R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem matrix_eq_lem_334 (R : Type) [CommRing R] : complexAnalyticDef_30 R (1 : IsMultiplicativeSpectrumPoint g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem measurable_abs_sum_le_lem_2 {K m n V : Type} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [AddCommGroup V]
    [Module K V] (μ : Matrix m n K →ₗ[K] V) (x : Matrix m n K) :
    μ x = ∑ a : m × n, x a.1 a.2 • μ (single a.1 a.2 1) := by
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [Fintype.sum_prod_type, map_sum, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem polynomial_rings_prop_of_abs_lem_38 {K V : Type} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) :
    ∃ P : V →ₗ[K] V, (∀ x, P x ∈ W) ∧ ∀ x ∈ W, P x = x := by
  obtain ⟨f, hf⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  exact ⟨W.subtype ∘ₗ f, fun x => (f x).2, fun x hx => congrArg Subtype.val (LinearMap.congr_fun hf ⟨x, hx⟩)⟩

section
variable {Γ : Type} [Group Γ] {π : Γ →* IsMultiplicativeSpectrumPoint g}

omit [Group Γ] in
theorem artin_galois_lt_of_sum_lem {S ι : Type} [Fintype ι] [SetLike S (Γ → ℚ)] [AddSubmonoidClass S (Γ → ℚ)] {A : S} {f : ι → Γ → ℚ}
    (h : ∀ i, f i ∈ A) : (fun γ => ∑ i, f i γ) ∈ A := by
  have h1 := sum_mem (S := A) (t := Finset.univ) fun i _ => h i
  rwa [Finset.sum_fn] at h1
theorem matrix_linear_mem_lem_332 (a : ℚ) : (fun _ => a) ∈ mvpoly_poly_tot_deg_exists_lem π := (mvpoly_poly_tot_deg_exists_lem π).algebraMap_mem a
theorem abs_eq_lem_568 {f f' : Γ → ℚ} (h : f ∈ mvpoly_poly_tot_deg_exists_lem π) (h' : f' ∈ mvpoly_poly_tot_deg_exists_lem π) : (fun γ => f γ * f' γ) ∈ mvpoly_poly_tot_deg_exists_lem π := mul_mem h h'
theorem matrix_linear_mem_lem_892 {f f' : Γ → ℚ} (h : f ∈ mvpoly_poly_tot_deg_exists_lem π) (h' : f' ∈ mvpoly_poly_tot_deg_exists_lem π) : (fun γ => f γ + f' γ) ∈ mvpoly_poly_tot_deg_exists_lem π := add_mem h h'
theorem matrix_linear_mem_lem_2342 {f f' : Γ → ℚ} (h : f ∈ mvpoly_poly_tot_deg_exists_lem π) (h' : f' ∈ mvpoly_poly_tot_deg_exists_lem π) : (fun γ => f γ - f' γ) ∈ mvpoly_poly_tot_deg_exists_lem π := sub_mem h h'
theorem mvpoly_poly_sum_mem_lem_30 {S : Type} [SetLike S (Γ → ℚ)] {A : S} {f f' : Γ → ℚ} (h : f ∈ A) (e : ∀ γ, f' γ = f γ) : f' ∈ A :=
  (funext e : f' = f) ▸ h
def MatrixLinearNs730 (π : Γ →* IsMultiplicativeSpectrumPoint g) {m n : Type} (x : Γ → Matrix m n ℚ) : Prop := ∀ i j, (fun γ => x γ i j) ∈ mvpoly_poly_tot_deg_exists_lem π
theorem matrix_eq_lem_2604 : MatrixLinearNs730 π fun γ => complexAnalyticDef_30 ℚ (π γ) := fun i j => Algebra.subset_adjoin ⟨(i, j), rfl⟩
theorem matrix_eq_lem_928 {m n : Type} (x : Matrix m n ℚ) : MatrixLinearNs730 π fun _ => x := fun _ _ => matrix_linear_mem_lem_332 _
theorem MatrixLinearNs730.mul {m n k : Type} [Fintype n] {x : Γ → Matrix m n ℚ} {y : Γ → Matrix n k ℚ} (h : MatrixLinearNs730 π x) (h' : MatrixLinearNs730 π y) :
    MatrixLinearNs730 π fun γ => x γ * y γ := fun i j => artin_galois_lt_of_sum_lem fun l => abs_eq_lem_568 (h i l) (h' l j)
theorem MatrixLinearNs730.lin_indep_exists_lem {m n : Type} [Fintype m] [Fintype n] {x : Γ → Matrix m n ℚ} (h : MatrixLinearNs730 π x)
    {μ : Γ → Matrix m n ℚ →ₗ[ℚ] ℚ} (hμ : ∀ y, (fun γ => μ γ y) ∈ mvpoly_poly_tot_deg_exists_lem π) : (fun γ => μ γ (x γ)) ∈ mvpoly_poly_tot_deg_exists_lem π := by
  classical
  exact mvpoly_poly_sum_mem_lem_30 (artin_galois_lt_of_sum_lem fun a : m × n => abs_eq_lem_568 (h a.1 a.2) (hμ (single a.1 a.2 1))) fun γ => measurable_abs_sum_le_lem_2 _ _
theorem MatrixLinearNs730.matrix_linear_prop_of_mvpoly_poly_lem_16 {m n : Type} [Fintype m] [Fintype n] {x : Γ → Matrix m n ℚ} (h : MatrixLinearNs730 π x)
    (μ : Matrix m n ℚ →ₗ[ℚ] ℚ) : (fun γ => μ (x γ)) ∈ mvpoly_poly_tot_deg_exists_lem π := h.lin_indep_exists_lem (μ := fun _ => μ) fun _ => matrix_linear_mem_lem_332 _

theorem SumStruct12 {f : Γ → ℚ} (hf : f ∈ mvpoly_poly_tot_deg_exists_lem π) : ∃ (ι : Type) (_ : Fintype ι) (u w : ι → Γ → ℚ),
    (∀ k, u k ∈ mvpoly_poly_tot_deg_exists_lem π ∧ w k ∈ mvpoly_poly_tot_deg_exists_lem π) ∧ ∀ γ δ, f (γ * δ) = ∑ k, u k γ * w k δ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨PolynomialRingsNs1822 g, inferInstance, fun k γ => complexAnalyticDef_30 ℚ (π γ) a.1 k, fun k γ => complexAnalyticDef_30 ℚ (π γ) k a.2,
      fun k => ⟨matrix_eq_lem_2604 _ _, matrix_eq_lem_2604 _ _⟩, fun γ δ => by
        rw [← Matrix.mul_apply, ← matrix_eq_lem_660, ← map_mul]; rfl⟩
  | algebraMap a =>
    exact ⟨Unit, inferInstance, fun _ _ => a, fun _ _ => 1, fun _ => ⟨matrix_linear_mem_lem_332 _, matrix_linear_mem_lem_332 _⟩, fun γ δ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ι, _, u, w, h1, h2⟩ := hx
    obtain ⟨ι', _, u', w', h_eq_hyp_8490, h2'⟩ := hy
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim u u', Sum.elim w w', ?_, fun γ δ => ?_⟩
    · rintro (k | k)
      exacts [h1 k, h_eq_hyp_8490 k]
    · rw [Fintype.sum_sum_type, Pi.add_apply, h2, h2']; rfl
  | mul x y _ _ hx hy =>
    obtain ⟨ι, _, u, w, h1, h2⟩ := hx
    obtain ⟨ι', _, u', w', h_eq_hyp_8490, h2'⟩ := hy
    refine ⟨ι × ι', inferInstance, fun k γ => u k.1 γ * u' k.2 γ, fun k γ => w k.1 γ * w' k.2 γ,
      fun k => ⟨abs_eq_lem_568 (h1 _).1 (h_eq_hyp_8490 _).1, abs_eq_lem_568 (h1 _).2 (h_eq_hyp_8490 _).2⟩, fun γ δ => ?_⟩
    rw [Fintype.sum_prod_type, Pi.mul_apply, h2, h2', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem matrix_linear_mem_lem_1032 {f : Γ → ℚ} (hf : f ∈ mvpoly_poly_tot_deg_exists_lem π) (δ : Γ) : (fun γ => f (γ * δ)) ∈ mvpoly_poly_tot_deg_exists_lem π :=
  let ⟨_, _, _, _, h1, h2⟩ := SumStruct12 hf
  mvpoly_poly_sum_mem_lem_30 (artin_galois_lt_of_sum_lem fun k => abs_eq_lem_568 (h1 k).1 (matrix_linear_mem_lem_332 _)) fun γ => h2 γ δ
theorem matrix_linear_mem_lem_1718 {f : Γ → ℚ} (hf : f ∈ mvpoly_poly_tot_deg_exists_lem π) (δ : Γ) : (fun γ => f (δ * γ)) ∈ mvpoly_poly_tot_deg_exists_lem π :=
  let ⟨_, _, _, _, h1, h2⟩ := SumStruct12 hf
  mvpoly_poly_sum_mem_lem_30 (artin_galois_lt_of_sum_lem fun k => abs_eq_lem_568 (matrix_linear_mem_lem_332 _) (h1 k).2) fun γ => h2 δ γ
theorem matrix_eq_lem_1208 {f : Γ → ℚ} (hf : f ∈ mvpoly_poly_tot_deg_exists_lem π) : (fun γ => f γ⁻¹) ∈ mvpoly_poly_tot_deg_exists_lem π := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have h : MatrixLinearNs730 π fun γ => (-J (Fin g) ℤ).map (Int.castRingHom ℚ) * (complexAnalyticDef_30 ℚ (π γ))ᵀ *
        (J (Fin g) ℤ).map (Int.castRingHom ℚ) :=
      ((matrix_eq_lem_928 _).mul fun i j => matrix_eq_lem_2604 j i).mul (matrix_eq_lem_928 _)
    refine mvpoly_poly_sum_mem_lem_30 (h a.1 a.2) fun γ => ?_
    have e : (complexAnalyticDef_30 ℚ (π γ))ᵀ = ((π γ).1ᵀ).map (Int.castRingHom ℚ) := rfl
    beta_reduce
    rw [e, ← Matrix.map_mul, ← Matrix.map_mul, ← SymplecticGroup.coe_inv, ← map_inv]
    rfl
  | algebraMap a => exact matrix_linear_mem_lem_332 a
  | add x y _ _ hx hy => exact matrix_linear_mem_lem_892 hx hy
  | mul x y _ _ hx hy => exact abs_eq_lem_568 hx hy
end

theorem co : TorsionPoints := fun _ _ _ _ f hf => by
  refine ⟨matrix_eq_lem_1208 hf, fun δ δ' => matrix_linear_mem_lem_1718 (matrix_linear_mem_lem_1032 hf δ') δ, ?_⟩
  obtain ⟨ι, _, u, w, h1, h2⟩ := SumStruct12 hf
  exact ⟨_, u ∘ (Fintype.equivFin ι).symm, w ∘ (Fintype.equivFin ι).symm, fun k => h1 _, fun γ δ => by
    rw [h2, ← Equiv.sum_comp (Fintype.equivFin ι).symm]; rfl⟩

theorem matrix_linear_eq_lem_4872 : IsSubmoduleSumMemPred := by
  intro g Γ _ π 𝒩 ι _ m t hmul hR hm hs δ₀
  classical
  choose κ _ u w h1 h2 using fun a => SumStruct12 (hm a).1
  let Φ : ((Σ a, κ a) → ℚ) →ₗ[ℚ] Γ → ℚ := Fintype.linearCombination ℚ fun i γ => u i.1 i.2 γ * t i.1 γ
  have hΦ : ∀ δ γ, Φ (fun i => w i.1 i.2 δ) γ = ∑ a, m a (γ * δ) * t a γ := fun δ γ => by
    simp only [Φ, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h2, Finset.sum_mul,
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨P, hP1, hP2⟩ := polynomial_rings_prop_of_abs_lem_38 (𝒩.comap Φ)
  have hw : ∀ δ, (fun i : Σ a, κ a => w i.1 i.2 δ) ∈ 𝒩.comap Φ := fun δ =>
    mvpoly_poly_sum_mem_lem_30 (A := 𝒩) (𝒩.sub_mem (hR _ hs δ) (artin_galois_lt_of_sum_lem fun a => hmul _ (matrix_linear_mem_lem_1032 (hm a).1 δ) _ ((hm a).2 δ))) fun γ => by
      rw [hΦ, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by rw [Pi.mul_apply]; ring
  refine mvpoly_poly_sum_mem_lem_30 (artin_galois_lt_of_sum_lem fun i : Σ a, κ a => hmul _ (matrix_eq_lem_1208 (matrix_linear_mem_lem_1032 (h1 i.1 i.2).2 δ₀)) _
    (hP1 (Pi.single i 1))) fun γ => ?_
  have h3 := hΦ (γ⁻¹ * δ₀) γ
  rw [mul_inv_cancel_left, ← hP2 _ (hw _), pi_eq_sum_univ' (fun i : Σ a, κ a => w i.1 i.2 (γ⁻¹ * δ₀))] at h3
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
  exact h3.symm

theorem coreArithmeticDef_2782 : IsSubmoduleExistsPred42 := by
  intro g r Γ _ π b K hM hb h
  obtain ⟨P, hP1, hP2⟩ := polynomial_rings_prop_of_abs_lem_38 K
  obtain ⟨s, t, ht, hs⟩ := hM (Set.range fun (a : artinGaloisDef_1040 g × Fin r) γ => (b γ - P (b γ)) a.1 a.2) (Set.finite_range _) (by
    rintro _ ⟨a, rfl⟩
    exact h (entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ (LinearMap.id - P)) fun x hx => by simp [hP2 x hx])
  refine ⟨∑ δ ∈ s, t δ • b δ, fun γ => ?_⟩
  have e1 : b γ + complexAnalyticDef_30 ℚ (π γ) * ∑ δ ∈ s, t δ • b δ = ∑ δ ∈ s, t δ • b (γ * δ) := by
    simp only [hb, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ht, one_smul, Matrix.mul_sum, Matrix.mul_smul]
  have e2 : ∑ δ ∈ s, t δ • (b (γ * δ) - P (b (γ * δ))) = ∑ δ ∈ s, t δ • (b δ - P (b δ)) := by
    ext i j
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hs _ ⟨(i, j), rfl⟩ γ
  simp only [smul_sub, Finset.sum_sub_distrib] at e2
  rw [e1, sub_eq_sub_iff_sub_eq_sub.1 e2]
  exact K.sub_mem (K.sum_mem fun _ _ => K.smul_mem _ (hP1 _)) (K.sum_mem fun _ _ => K.smul_mem _ (hP1 _))

section
variable {Γ : Type} [Group Γ] {π : Γ →* IsMultiplicativeSpectrumPoint g} {b : Γ → MatrixLinearNs2262 g r ℚ} {c : Γ → MatrixLinearNs1734 r ℚ} {B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)}
  {L : Sub r}

theorem core_arithmetic_le_lem_5074 (A : SubmoduleStruct46 π b c B L) {μ : Γ → MatrixLinearNs2262 g r ℚ →ₗ[ℚ] ℚ} (hμ : ∀ x, (fun γ => μ γ x) ∈ mvpoly_poly_tot_deg_exists_lem π)
    (h : (fun γ => μ γ (b γ)) ∈ mvpoly_poly_tot_deg_exists_lem π) (δ : Γ) : ∀ x ∈ B, μ δ x = 0 := by
  have e : ∀ γ δ, μ δ (b γ) = ∑ a : artinGaloisDef_1040 g × Fin r, μ δ (single a.1 a.2 1) * b γ a.1 a.2 := fun γ δ => by
    rw [measurable_abs_sum_le_lem_2]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine A.core_arithmetic_prop_of_abs_lem_28 _ (mvpoly_poly_sum_mem_lem_30 (A := Subalgebra.toSubmodule (mvpoly_poly_tot_deg_exists_lem π)) (matrix_linear_eq_lem_4872 g Γ π _ (artinGaloisDef_1040 g × Fin r)
    (fun a γ => μ γ (single a.1 a.2 1)) (fun a γ => b γ a.1 a.2) (fun f hf n hn => (mvpoly_poly_tot_deg_exists_lem π).mul_mem hf hn)
    (fun n hn δ => matrix_linear_mem_lem_1032 hn δ) (fun a => ⟨hμ _, fun δ => ?_⟩) (mvpoly_poly_sum_mem_lem_30 h fun γ => (e γ γ).symm) δ) fun γ => e γ δ)
  exact mvpoly_poly_sum_mem_lem_30 ((matrix_eq_lem_2604.mul (matrix_eq_lem_928 (b δ))) a.1 a.2) fun γ => by rw [A.IsAbsPropPred42.deriv_eq_lem_116, Matrix.add_apply, add_sub_cancel_left]

theorem log_prop_of_val_lem (A : SubmoduleStruct46 π b c B L) (l : MatrixLinearNs1734 r ℚ →ₗ[ℚ] ℚ) (q : MatrixLinearNs2262 g r ℚ →ₗ[ℚ] MatrixLinearNs2262 g r ℚ →ₗ[ℚ] ℚ)
    {ν : Γ → MatrixLinearNs2262 g r ℚ →ₗ[ℚ] ℚ} {n : Γ → ℚ} (hν : ∀ x, (fun γ => ν γ x) ∈ mvpoly_poly_tot_deg_exists_lem π) (hn : n ∈ mvpoly_poly_tot_deg_exists_lem π)
    (h : ∀ γ, l (c γ) + q (b γ) (b γ) = ν γ (b γ) + n γ) : (∀ S ∈ L, l S = 0) ∧ ∀ x ∈ B, q x x = 0 := by
  obtain ⟨β, hβ⟩ : ∃ β : MatrixLinearNs2262 g r ℚ →ₗ[ℚ] MatrixLinearNs2262 g r ℚ →ₗ[ℚ] ℚ, ∀ x y, β x y = 2⁻¹ * l (matrixLinearDef_962 x y) + q x y + q y x :=
    ⟨(2⁻¹ : ℚ) • (matrixDef_206 ℚ).compr₂ l + q + q.flip, fun _ _ => rfl⟩
  have hy : ∀ δ, MatrixLinearNs730 π fun γ => complexAnalyticDef_30 ℚ (π γ) * b δ := fun δ => matrix_eq_lem_2604.mul (matrix_eq_lem_928 _)
  have h1 : ∀ δ, ∀ x ∈ B, β x (b δ) = ν δ x - ν 1 x := by
    intro δ x hx
    have h2 := core_arithmetic_le_lem_5074 A (μ := fun γ => β.flip (complexAnalyticDef_30 ℚ (π γ) * b δ) - ν (γ * δ) + ν γ)
      (fun x => matrix_linear_mem_lem_892 (matrix_linear_mem_lem_2342 ((hy δ).matrix_linear_prop_of_mvpoly_poly_lem_16 (β x)) (matrix_linear_mem_lem_1032 (hν x) δ)) (hν x))
      (mvpoly_poly_sum_mem_lem_30 (matrix_linear_mem_lem_2342 (matrix_linear_mem_lem_2342 (matrix_linear_mem_lem_892 ((hy δ).lin_indep_exists_lem (μ := fun γ => ν (γ * δ)) fun x => matrix_linear_mem_lem_1032 (hν x) δ)
        (matrix_linear_mem_lem_2342 (matrix_linear_mem_lem_1032 hn δ) hn)) (matrix_linear_mem_lem_332 (l (c δ))))
        ((hy δ).lin_indep_exists_lem (μ := fun γ => q (complexAnalyticDef_30 ℚ (π γ) * b δ)) fun x => (hy δ).matrix_linear_prop_of_mvpoly_poly_lem_16 (q.flip x))) fun γ => by
        have e1 := h (γ * δ)
        have e2 := h γ
        rw [A.IsAbsPropPred42.matrix_det_eq_zero_lem_2, A.IsAbsPropPred42.deriv_eq_lem_116] at e1
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply, hβ,
          smul_eq_mul] at e1 ⊢
        linarith) 1 x hx
    simp only [map_one, matrix_eq_lem_334, Matrix.one_mul, one_mul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.flip_apply] at h2
    linarith
  have h2 : ∀ x ∈ B, ∀ y ∈ B, β x y = 0 := fun x hx =>
    A.core_arithmetic_prop_of_abs_lem_28 _ (mvpoly_poly_sum_mem_lem_30 (matrix_linear_mem_lem_2342 (hν x) (matrix_linear_mem_lem_332 (ν 1 x))) fun δ => h1 δ x hx)
  have h3 : ∀ x ∈ B, q x x = 0 := fun x hx => by
    have := h2 x hx x hx
    rw [hβ, matrix_linear_eq_zero_lem_718, map_zero] at this
    linarith
  have h4 : ∀ x ∈ B, ∀ y ∈ B, l (matrixLinearDef_962 x y) = 0 := fun x hx y hy => by
    have e1 := h2 x hx y hy
    have e2 := h2 y hy x hx
    rw [hβ] at e1 e2
    rw [matrix_linear_eq_zero_lem_84 y x, map_neg] at e2
    linarith
  have h5 : ∀ γ, l (c γ) = ν 1 (b γ) + n γ := fun γ => by
    have e1 := h γ
    have e2 := h1 γ _ (A.mem γ).1
    rw [h2 _ (A.mem γ).1 _ (A.mem γ).1] at e2
    rw [h3 _ (A.mem γ).1] at e1
    linarith
  have core_arithmetic_eq_lem_23628 : ∀ γ δ, ν 1 (complexAnalyticDef_30 ℚ (π γ) * b δ) - ν 1 (b δ) = n γ + n δ - n (γ * δ) := fun γ δ => by
    have e1 := h5 (γ * δ)
    rw [A.IsAbsPropPred42.matrix_det_eq_zero_lem_2, A.IsAbsPropPred42.deriv_eq_lem_116, map_add, map_add, map_add, map_smul, h4 _ (A.mem γ).1 _ (A.artin_galois_exists_of_submodule_lem γ _ (A.mem δ).1),
      smul_zero, h5, h5] at e1
    linarith
  have h7 : ∀ γ δ, n (γ * δ) = n γ + n δ := fun γ δ => by
    have e1 : ν 1 (complexAnalyticDef_30 ℚ (π γ) * b δ) - ν 1 (b δ) = 0 :=
      A.core_arithmetic_prop_of_abs_lem_28 (ν 1 ∘ₗ mulLeftLinearMap (Fin r) ℚ (complexAnalyticDef_30 ℚ (π γ)) - ν 1)
        (mvpoly_poly_sum_mem_lem_30 (matrix_linear_mem_lem_2342 (matrix_linear_mem_lem_892 (matrix_linear_mem_lem_332 (n γ)) hn) (matrix_linear_mem_lem_1718 hn γ)) fun δ => core_arithmetic_eq_lem_23628 γ δ) _ (A.mem δ).1
    linarith [core_arithmetic_eq_lem_23628 γ δ]
  obtain ⟨s, t, ht, hs⟩ := A.mean {n} (Set.finite_singleton _) (Set.singleton_subset_iff.2 hn)
  refine ⟨A.mvpoly_poly_deg_eq_lem_6 l (-ν 1) h4 fun γ => ?_, h3⟩
  have e1 := hs n rfl γ
  simp only [h7, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht] at e1
  rw [h5, LinearMap.neg_apply]
  linarith

def WittSubspaceWeightNs10 (π : Γ →* IsMultiplicativeSpectrumPoint g) (b : Γ → MatrixLinearNs2262 g r ℚ) : Submodule ℚ (Γ → ℚ) where
  carrier := {f | ∃ ν : Γ → MatrixLinearNs2262 g r ℚ →ₗ[ℚ] ℚ, (∀ x, (fun γ => ν γ x) ∈ mvpoly_poly_tot_deg_exists_lem π) ∧
    ∃ n ∈ mvpoly_poly_tot_deg_exists_lem π, ∀ γ, f γ = ν γ (b γ) + n γ}
  zero_mem' := ⟨0, fun _ => matrix_linear_mem_lem_332 0, 0, zero_mem _, fun _ => by simp⟩
  add_mem' := fun ⟨ν, h1, n, h2, h3⟩ ⟨ν', h_eq_hyp_8490, n', h2', h_eq_hyp_9622⟩ =>
    ⟨ν + ν', fun x => matrix_linear_mem_lem_892 (h1 x) (h_eq_hyp_8490 x), n + n', add_mem h2 h2', fun γ => by
      simp only [Pi.add_apply, LinearMap.add_apply, h3, h_eq_hyp_9622]; ring⟩
  smul_mem' := fun a _ ⟨ν, h1, n, h2, h3⟩ =>
    ⟨a • ν, fun x => abs_eq_lem_568 (matrix_linear_mem_lem_332 a) (h1 x), a • n, (mvpoly_poly_tot_deg_exists_lem π).smul_mem h2 a, fun γ => by
      simp only [Pi.smul_apply, LinearMap.smul_apply, h3, smul_add]⟩
end

theorem deg_ne_lem : IsArtinGaloisExistsPred578 := by
  intro g r Γ _ π b c B L A l q μ m hl hq hμ hm h
  have hy : ∀ δ, MatrixLinearNs730 π fun γ => complexAnalyticDef_30 ℚ (π γ) * b δ := fun δ => matrix_eq_lem_2604.mul (matrix_eq_lem_928 _)
  let mm : (Fin r × Fin r) ⊕ (artinGaloisDef_1040 g × Fin r) × (artinGaloisDef_1040 g × Fin r) → Γ → ℚ :=
    Sum.elim (fun a γ => l γ (single a.1 a.2 1)) fun a γ => q γ (single a.1.1 a.1.2 1) (single a.2.1 a.2.2 1)
  let tt : (Fin r × Fin r) ⊕ (artinGaloisDef_1040 g × Fin r) × (artinGaloisDef_1040 g × Fin r) → Γ → ℚ :=
    Sum.elim (fun a γ => c γ a.1 a.2) fun a γ => b γ a.1.1 a.1.2 * b γ a.2.1 a.2.2
  have e : ∀ γ δ, ∑ a, mm a δ * tt a γ = l δ (c γ) + q δ (b γ) (b γ) := fun γ δ => by
    rw [Fintype.sum_sum_type, measurable_abs_sum_le_lem_2 (l δ), measurable_abs_sum_le_lem_2 (q δ), LinearMap.sum_apply,
      Fintype.sum_prod_type (α₁ := artinGaloisDef_1040 g × Fin r)]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (Finset.sum_congr rfl fun a _ => ?_)
    rw [LinearMap.smul_apply, measurable_abs_sum_le_lem_2 (q δ _), Finset.smul_sum]
    exact Finset.sum_congr rfl fun a' _ => by simp only [mm, tt, Sum.elim_inr, smul_eq_mul]; ring
  have k : ∀ δ, (∀ S ∈ L, l δ S = 0) ∧ ∀ x ∈ B, q δ x x = 0 := by
    intro δ
    obtain ⟨ν, h1, n, h2, h3⟩ := matrix_linear_eq_lem_4872 g Γ π (WittSubspaceWeightNs10 π b) _ mm tt
      (fun f hf _ ⟨ν, h1, n, h2, h3⟩ => ⟨fun γ => f γ • ν γ, fun x => abs_eq_lem_568 hf (h1 x), f * n, mul_mem hf h2,
        fun γ => by simp only [Pi.mul_apply, LinearMap.smul_apply, h3, smul_eq_mul, mul_add]⟩)
      (fun _ ⟨ν, h1, n, h2, h3⟩ δ => ⟨fun γ => ν (γ * δ), fun x => matrix_linear_mem_lem_1032 (h1 x) δ, _,
        matrix_linear_mem_lem_892 ((hy δ).lin_indep_exists_lem (μ := fun γ => ν (γ * δ)) fun x => matrix_linear_mem_lem_1032 (h1 x) δ) (matrix_linear_mem_lem_1032 h2 δ), fun γ => by
          simp only [h3, A.IsAbsPropPred42.deriv_eq_lem_116, map_add, add_assoc]⟩)
      (by
        rintro (a | a)
        · refine ⟨hl _, fun δ => ⟨fun γ => (2⁻¹ : ℚ) • entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ
            (matrixDef_206 ℚ).flip (complexAnalyticDef_30 ℚ (π γ) * b δ), fun x => (hy δ).matrix_linear_prop_of_mvpoly_poly_lem_16 ((2⁻¹ : ℚ) • entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ matrixDef_206 ℚ x),
            _, matrix_linear_mem_lem_332 (c δ a.1 a.2), fun γ => ?_⟩⟩
          simp only [tt, Sum.elim_inl, A.IsAbsPropPred42.matrix_det_eq_zero_lem_2, Matrix.add_apply, Matrix.smul_apply, LinearMap.smul_apply,
            LinearMap.comp_apply, LinearMap.flip_apply, matrix_linear_eq_lem_12076, entryLinearMap_apply]
          ring
        · refine ⟨hq _ _, fun δ => ⟨fun γ => (complexAnalyticDef_30 ℚ (π γ) * b δ) a.2.1 a.2.2 • entryLinearMap ℚ ℚ a.1.1 a.1.2 +
            (complexAnalyticDef_30 ℚ (π γ) * b δ) a.1.1 a.1.2 • entryLinearMap ℚ ℚ a.2.1 a.2.2,
            fun x => matrix_linear_mem_lem_892 (abs_eq_lem_568 (hy δ _ _) (matrix_linear_mem_lem_332 _)) (abs_eq_lem_568 (hy δ _ _) (matrix_linear_mem_lem_332 _)),
            _, abs_eq_lem_568 (hy δ a.1.1 a.1.2) (hy δ a.2.1 a.2.2), fun γ => ?_⟩⟩
          simp only [tt, Sum.elim_inr, A.IsAbsPropPred42.deriv_eq_lem_116, Matrix.add_apply, LinearMap.smul_apply, LinearMap.add_apply,
            entryLinearMap_apply, smul_eq_mul]
          ring)
      ⟨-μ, fun x => neg_mem (hμ x), -m, neg_mem hm, fun γ => by
        simp only [e, Pi.neg_apply, LinearMap.neg_apply]; linarith [h γ]⟩ δ
    exact log_prop_of_val_lem A _ _ h1 h2 fun γ => by rw [← e, ← h3]
  have h1 : ∀ γ, μ γ (b γ) = -m γ := fun γ => by
    have := h γ
    rw [(k γ).1 _ (A.mem γ).2, (k γ).2 _ (A.mem γ).1] at this
    linarith
  have h2 := core_arithmetic_le_lem_5074 A hμ (mvpoly_poly_sum_mem_lem_30 (neg_mem hm) h1)
  exact fun γ => ⟨(k γ).1, fun x hx => ⟨(k γ).2 x hx, h2 γ x hx⟩, by
    rw [← neg_eq_zero, ← h1, h2 γ _ (A.mem γ).1]⟩

theorem matrix_linear_eq_lem_11770 : IsMatrixLinearEqPred814 := fun _ => matrix_linear_eq_lem_4872
theorem mvpoly_poly_supp_le_lem_74 : matrix_linear_eq_lem_7916 := fun _ _ => deg_ne_lem

end OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
