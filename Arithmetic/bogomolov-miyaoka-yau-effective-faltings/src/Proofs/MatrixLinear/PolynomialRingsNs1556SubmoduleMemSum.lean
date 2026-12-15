module
public import Proofs.WittSubspace.LogCotangentIntegralAt
public import Proofs.PolynomialRings.PolynomialRingsNs1556PolynomialRingsEqPart2
public import Proofs.PolynomialRings.PolynomialRingsNs1556DerivTotDeg
public import Proofs.PolynomialRings.PolynomialRingsNs1556DerivTotDegPart2
public import Proofs.MatrixLinear.MatrixLinearNs2080IdealMemMvpoly
public import Proofs.ArtinGalois.LogCotangentPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1556
open MvPolynomial

theorem submodule_mem_of_sum_lem_2 {E K : Type} [Field E] [Field K] [Algebra E K] {g m p : ℕ}
    (e : Fin m → Fin g → E) (lam : Fin p → Fin g → E)
    (h_submodule_eq_hyp_12 : ∀ t : Fin g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    (t : Fin g → K) (ht : ∀ i, ∑ a, lam i a • t a = 0) :
    t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := by
  classical
  obtain ⟨p', h_step_hyp_60558, h_norm_lt_hyp_6⟩ := MatrixLinearNs2080.submodule_sum_iff_lem_4 (K := K) e
  refine (h_norm_lt_hyp_6 t).1 fun i' => ?_
  let SchemesCurvesNs922 : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ a, lam i a • LinearMap.proj a
  let MvpolyPolyStruct378 : (Fin g → E) →ₗ[E] E := ∑ a, h_step_hyp_60558 i' a • LinearMap.proj a
  have det_exists_lem_30 : ⨅ i, LinearMap.ker (SchemesCurvesNs922 i) ≤ LinearMap.ker MvpolyPolyStruct378 := by
    intro s hs
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hs ⊢
    have hs' : ∀ i, ∑ a, lam i a * s a = 0 := fun i => by simpa [SchemesCurvesNs922] using hs i
    have hK := (h_norm_lt_hyp_6 fun a => algebraMap E K (s a)).2 (MatrixLinearNs2080.ideal_mem_of_mvpoly_poly_lem_50 (h_submodule_eq_hyp_12 s hs')) i'
    simp only [Algebra.smul_def, ← map_mul, ← map_sum] at hK
    simpa [MvpolyPolyStruct378] using (algebraMap E K).injective (hK.trans (map_zero _).symm)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker det_exists_lem_30)
  have h_step_hyp_40776 : ∀ a, h_step_hyp_60558 i' a = ∑ i, μ i * lam i a := by
    intro a
    have := congrArg (fun F : (Fin g → E) →ₗ[E] E => F (Pi.single a 1)) hμ
    simpa [MvpolyPolyStruct378, SchemesCurvesNs922, Pi.single_apply] using this.symm
  simp_rw [h_step_hyp_40776, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.smul_sum, ht]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}

theorem sum_eq_lem_1570 {E L : Type} [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] (lam : Fin ω.g → E) (o : Fin (r + 1)) (x : Fin (r + 1) → L) (D : L → L) :
    ∑ a, lam a • ω.value_2 a o x D = ∑ l, (∑ a, lam a • aeval x (ω.c a o l)) * D (x l) := by
  simp only [PolynomialRingsNs1216.value_2, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc]
  exact Finset.sum_comm

theorem artin_galois_eq_lem_9176 {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L')
    {o : Fin (r + 1)} {x : Fin (r + 1) → L} (h : ω.IsAbelianHeightsEqZeroPred8 o x) : ω.IsAbelianHeightsEqZeroPred8 o fun l => f (x l) :=
  ⟨h.1, show f (x o) = 1 by rw [h.2.1, map_one], fun i => by rw [MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32, h.2.2 i, map_zero]⟩

theorem artin_galois_eq_of_mvpoly_poly_lem_134 {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L')
    (a : Fin ω.g) (o : Fin (r + 1)) (x : Fin (r + 1) → L) (D : L → L) (D' : L' → L')
    (h : ∀ l, D' (f (x l)) = f (D (x l))) : ω.value_2 a o (fun l => f (x l)) D' = f (ω.value_2 a o x D) := by
  simp only [PolynomialRingsNs1216.value_2, h, MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32, map_sum, map_mul]

def matrixLinearDef_56 {E L : Type} [Field E] [Field L] [Algebra E L] (x : L) : Derivation E L L →ₗ[L] L where
  toFun D := D x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrix_linear_eq_lem_164 {E L : Type} [Field E] [Field L] [Algebra E L] (x : L) (D : Derivation E L L) :
    matrixLinearDef_56 x D = D x := rfl

theorem sum_mem_lem_590 {E L : Type} [Field E] [Field L] [Algebra E L] {m : ℕ} (c : Fin m → L)
    (D : Fin m → Derivation E L L) (x : L) : (∑ j, c j • D j) x = ∑ j, c j * D j x := by
  rw [← matrix_linear_eq_lem_164, map_sum]
  rfl

theorem sum_eq_zero_lem_248 {E K K₂ : Type} [Field E] [CharZero E] [Field K] [Field K₂] [Algebra k E]
    [Algebra E K] [Algebra k K] [IsScalarTower k E K] [Algebra E K₂] [Algebra k K₂] [IsScalarTower k E K₂]
    (i' : K →ₐ[E] K₂) (lam : Fin ω.g → E) {o : Fin (r + 1)} {β : Fin (r + 1) → K}
    (h1 : ∀ D : Derivation E K K, ∑ a, lam a • ω.value_2 a o β D = 0) (D : Derivation E K₂ K₂) :
    ∑ a, lam a • ω.value_2 a o (fun l => i' (β l)) D = 0 := by
  obtain ⟨h, -, h_step_hyp_31070⟩ := sum_eq_zero_of_mvpoly_poly_lem_4 (E := E) β
  have mvpoly_poly_coeff_eq_lem_106 : ∀ q : MvPolynomial (Fin (r + 1)) k, aeval (fun l => i' (β l)) q = i' (aeval β q) := fun q =>
    MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (i'.restrictScalars k) β q
  let a : Fin (r + 1) → (⊤ : Subalgebra E K) := fun l => ⟨∑ a, lam a • aeval β (ω.c a o l), trivial⟩
  have ha : ∀ D₀ : Derivation E K K, ∑ l, (a l : K) * D₀ (β l) = 0 := fun D₀ =>
    (sum_eq_lem_1570 lam o β D₀).symm.trans (h1 D₀)
  have := h_step_hyp_31070 ⊤ (fun _ => trivial) (fun _ => trivial) a ha K₂ (i'.comp Subalgebra.topEquiv.toAlgHom) D
  rw [sum_eq_lem_1570]
  simpa [a, mvpoly_poly_coeff_eq_lem_106, map_sum] using this

theorem sum_eq_of_matrix_det_lem_6 {E K₂ : Type} [Field E] [Field K₂] [Algebra k E] [Algebra k K₂] [Algebra E K₂]
    [IsScalarTower k E K₂] {m p m' : ℕ} (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E)
    (h_submodule_eq_hyp_12 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    (o' : Fin (r + 1)) (z' : Fin (r + 1) → K₂) (σ : Fin m' → Fin (r + 1)) (D' : Fin m → Derivation E K₂ K₂)
    (det_exists_lem_30 : ∀ D : Derivation E K₂ K₂, (∀ a, ω.value_2 a o' z' D = 0) → ∀ l, D (z' l) = 0)
    (h_mem_hyp_1520 : ∀ j a, ω.value_2 a o' z' (D' j) = -algebraMap E K₂ (e j a))
    (hσ : ∀ α : Fin m → K₂, (∀ s, ∑ j, α j * D' j (z' (σ s)) = 0) → ∀ l, ∑ j, α j * D' j (z' l) = 0)
    (l : Fin (r + 1)) :
    ∃ (A : Fin p → K₂) (B : Fin m' → K₂), ∀ D : Derivation E K₂ K₂,
      D (z' l) = ∑ j, A j * ∑ a, lam j a • ω.value_2 a o' z' D + ∑ s, B s * D (z' (σ s)) := by
  classical
  let IsCoreArithmeticLePred80 : Fin ω.g → Derivation E K₂ K₂ →ₗ[K₂] K₂ := fun a => ∑ l, aeval z' (ω.c a o' l) • matrixLinearDef_56 (z' l)
  have h_step_hyp_54850 : ∀ a D, IsCoreArithmeticLePred80 a D = ω.value_2 a o' z' D := fun a D => by
    simp [IsCoreArithmeticLePred80, matrix_linear_eq_lem_164, PolynomialRingsNs1216.value_2, smul_eq_mul]
  let θ : Fin p → Derivation E K₂ K₂ →ₗ[K₂] K₂ := fun j => ∑ a, algebraMap E K₂ (lam j a) • IsCoreArithmeticLePred80 a
  have hθ : ∀ j D, θ j D = ∑ a, lam j a • ω.value_2 a o' z' D := fun j D => by
    simp [θ, h_step_hyp_54850, Algebra.smul_def]
  let SchemesCurvesNs922 : Fin p ⊕ Fin m' → Derivation E K₂ K₂ →ₗ[K₂] K₂ := Sum.elim θ fun s => matrixLinearDef_56 (z' (σ s))
  have key : matrixLinearDef_56 (z' l) ∈ Submodule.span K₂ (Set.range SchemesCurvesNs922) := by
    refine mem_span_of_iInf_ker_le_ker fun D hD => ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hD
    have h_sum_hyp_350 : ∀ j, ∑ a, lam j a • ω.value_2 a o' z' D = 0 := fun j => (hθ j D).symm.trans (hD (Sum.inl j))
    obtain ⟨α', hα'⟩ := (Submodule.mem_span_range_iff_exists_fun K₂).1
      (submodule_mem_of_sum_lem_2 e lam h_submodule_eq_hyp_12 (fun a => ω.value_2 a o' z' D) h_sum_hyp_350)
    have witt_subspace_eq_zero_lem_174 : ∀ l, D (z' l) + ∑ j, α' j * D' j (z' l) = 0 := by
      have hk := det_exists_lem_30 (D + ∑ j, α' j • D' j) fun a => by
        rw [← h_step_hyp_54850 a, map_add, map_sum]
        simp only [map_smul]
        simp only [h_step_hyp_54850, h_mem_hyp_1520, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
        have h3 := congrFun hα' a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
        rw [← h3, add_neg_cancel]
      intro l
      have h := hk l
      rwa [Derivation.add_apply, sum_mem_lem_590] at h
    have hs : ∀ s, ∑ j, α' j * D' j (z' (σ s)) = 0 := fun s => by
      have h := witt_subspace_eq_zero_lem_174 (σ s)
      rwa [show D (z' (σ s)) = 0 from hD (Sum.inr s), zero_add] at h
    rw [LinearMap.mem_ker, matrix_linear_eq_lem_164]
    have h := witt_subspace_eq_zero_lem_174 l
    rwa [hσ α' hs l, add_zero] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K₂).1 key
  refine ⟨fun j => c (Sum.inl j), fun s => c (Sum.inr s), fun D => ?_⟩
  have core_arithmetic_eq_lem_23628 := congrArg (fun F : Derivation E K₂ K₂ →ₗ[K₂] K₂ => F D) hc
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_sum_type, SchemesCurvesNs922,
    Sum.elim_inl, Sum.elim_inr, hθ, matrix_linear_eq_lem_164, smul_eq_mul] at core_arithmetic_eq_lem_23628
  exact core_arithmetic_eq_lem_23628.symm

theorem mvpoly_poly_eq_zero_lem_108 (hρ : Homogeneous2 ρ) (G : ω.PolynomialRingsNs1508) (mvpoly_poly_submodule_exists_lem_6 : ω.IsMvpolyPolySumExistsPred)
    {E K K₀ : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field K] [Field K₀] [Algebra k E] [Algebra E K]
    [Algebra k K] [IsScalarTower k E K] [Algebra E K₀] [Algebra k K₀] [IsScalarTower k E K₀]
    {m p : ℕ} (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E)
    (h_submodule_eq_hyp_12 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    {o : Fin (r + 1)} {β : Fin (r + 1) → K} (hβ : ω.IsAbelianHeightsEqZeroPred8 o β)
    (h1 : ∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.value_2 a o β D = 0)
    (h2 : ∀ j, ∃ D : Derivation E K K, ∀ a, ω.value_2 a o β D = algebraMap E K (e j a))
    {h_eq_hyp_7248 : Fin (r + 1)} {ζ : Fin (r + 1) → K₀} (hζ : ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 ζ) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K₀ →ₐ[E] K₂) (β₂ z' : Fin (r + 1) → K₂) (o' : Fin (r + 1)) (j₀ : Fin G.n) (m' : ℕ)
      (σ : Fin m' → Fin (r + 1)) (A : Fin (r + 1) → Fin p → K₂) (B : Fin (r + 1) → Fin m' → K₂),
      ω.IsAbelianHeightsEqZeroPred8 o β₂ ∧ ω.IsAbelianHeightsEqZeroPred8 o' z' ∧
      (∀ (D : Derivation E K₂ K₂) i, ∑ a, lam i a • ω.value_2 a o β₂ D = 0) ∧
      aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ o') ≠ 0 ∧
      (∀ l, z' l * aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ o') =
        aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ l)) ∧
      Function.Injective (eval₂Hom (i : K₀ →+* K₂) fun s => z' (σ s)) ∧
      ∀ (D : Derivation E K₂ K₂) l, D (z' l) =
        ∑ i, A l i * ∑ a, lam i a • ω.value_2 a o' z' D + ∑ s, B l s * D (z' (σ s)) := by
  classical
  obtain ⟨K₂, _, _, _, _, i, i', schemes_curves_eq_lem_3492⟩ := polynomial_rings_eq_zero_lem_208 k E K₀ K
  choose MatrixLinearNs1910 h_norm_hyp_46 using h2
  choose D' h_step_hyp_608 h_step_hyp_25948 using fun j => schemes_curves_eq_lem_3492 (MatrixLinearNs1910 j)
  set ζ₂ : Fin (r + 1) → K₂ := fun l => i (ζ l)
  set β₂ : Fin (r + 1) → K₂ := fun l => i' (β l)
  have hζ₂ : ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 ζ₂ := artin_galois_eq_lem_9176 (i.restrictScalars k) hζ
  have h_step_hyp_50378 : ω.IsAbelianHeightsEqZeroPred8 o β₂ := artin_galois_eq_lem_9176 (i'.restrictScalars k) hβ
  have hB : ∀ (D : Derivation E K₂ K₂) j, ∑ a, lam j a • ω.value_2 a o β₂ D = 0 := fun D j =>
    sum_eq_zero_lem_248 i' (lam j) (h1 · j) D
  have hint : ∀ {o : Fin (r + 1)} {x : Fin (r + 1) → K₂}, ω.IsAbelianHeightsEqZeroPred8 o x → Interior ω.Λ x :=
    fun h => ⟨_, h.1, by rw [h.2.1]; exact one_ne_zero⟩
  obtain ⟨h_eq_hyp_8500, h_le_hyp_2190⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ hζ₂.2.2 (hint hζ₂)
  obtain ⟨PB, h_le_hyp_15198⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ h_step_hyp_50378.2.2 (hint h_step_hyp_50378)
  obtain ⟨j₀, l₀, coeff_ne_zero_of_val_lem⟩ := G.complete K₂ h_eq_hyp_8500 PB ζ₂ β₂ h_le_hyp_2190 h_le_hyp_15198
  set lv : Fin (r + 1) → K₂ := fun l => aeval (Sum.elim ζ₂ β₂) (G.law j₀ l)
  have hsub : ((G.group K₂).sub h_eq_hyp_8500 PB).ConvexMeasureNs74 lv := G.sound K₂ h_eq_hyp_8500 PB ζ₂ β₂ h_le_hyp_2190 h_le_hyp_15198 j₀ l₀ coeff_ne_zero_of_val_lem
  obtain ⟨o', h_step_hyp_30536, ho'⟩ := hsub.polynomial_rings_eq_lem_40
  set z' : Fin (r + 1) → K₂ := (lv o')⁻¹ • lv
  have h_eq_hyp_1698 : ((G.group K₂).sub h_eq_hyp_8500 PB).ConvexMeasureNs74 z' := hsub.smul (inv_ne_zero ho')
  have h_step_hyp_22078 : ω.IsAbelianHeightsEqZeroPred8 o' z' := ⟨h_step_hyp_30536, by simp [z', ho'], h_eq_hyp_1698.mvpoly_poly_iff_lem_6 hρ⟩
  have hinv : ∀ (D : Derivation E K₂ K₂) a, ω.value_2 a o' z' D = ω.value_2 a h_eq_hyp_7248 ζ₂ D - ω.value_2 a o β₂ D :=
    fun D a => G.invariant K₂ h_eq_hyp_8500 PB ζ₂ β₂ z' h_eq_hyp_7248 o o' h_le_hyp_2190 h_le_hyp_15198 h_eq_hyp_1698 hζ₂ h_step_hyp_50378 h_step_hyp_22078 a (D.restrictScalars k)
  have h_mem_hyp_1520 : ∀ j a, ω.value_2 a o' z' (D' j) = -algebraMap E K₂ (e j a) := by
    intro j a
    have core_arithmetic_eq_lem_15176 := artin_galois_eq_of_mvpoly_poly_lem_134 (ω := ω) (i'.restrictScalars k) a o β (MatrixLinearNs1910 j) (D' j) (fun l => h_step_hyp_25948 j (β l))
    rw [h_norm_hyp_46] at core_arithmetic_eq_lem_15176
    rw [hinv, show ω.value_2 a o β₂ (D' j) = _ from core_arithmetic_eq_lem_15176.trans (i'.commutes _)]
    simp [PolynomialRingsNs1216.value_2, ζ₂, h_step_hyp_608]
  let CombinatoricsGraphNs978 : Matrix (Fin m) (Fin (r + 1)) K₂ := fun j l => D' j (z' l)
  obtain ⟨m', ev, σ, h_le_hyp_6394, hδ, h_step_hyp_47842⟩ :=
    MatrixLinearNs1930.submodule_exists_lem_8 (LinearMap.range (Matrix.vecMulLinear CombinatoricsGraphNs978))
  choose α hα using fun s => LinearMap.mem_range.1 (h_le_hyp_6394 s)
  let D'' : Fin m' → Derivation E K₂ K₂ := fun s => ∑ j, α s j • D' j
  have h_step_hyp_37104 : ∀ s l, D'' s (z' l) = ev s l := by
    intro s l
    rw [← hα s, sum_mem_lem_590]
    rfl
  have h_step_hyp_12342 : ∀ s a, D'' s (i a) = 0 := by
    intro s a
    simp [D'', sum_mem_lem_590, h_step_hyp_608]
  have hinj : Function.Injective (eval₂Hom (i : K₀ →+* K₂) fun s => z' (σ s)) :=
    inj_prop_lem_60 i _ D'' h_step_hyp_12342 fun s s' => by rw [h_step_hyp_37104]; exact hδ s s'
  have hσ : ∀ α : Fin m → K₂, (∀ s, ∑ j, α j * D' j (z' (σ s)) = 0) → ∀ l, ∑ j, α j * D' j (z' l) = 0 := by
    intro α hs l
    have h5 := h_step_hyp_47842 (Matrix.vecMulLinear CombinatoricsGraphNs978 α) ⟨α, rfl⟩
    have h0 : ∀ s, Matrix.vecMulLinear CombinatoricsGraphNs978 α (σ s) = 0 := hs
    simp only [h0, zero_smul, Finset.sum_const_zero] at h5
    exact congrFun h5 l
  choose A B hAB using sum_eq_of_matrix_det_lem_6 e lam h_submodule_eq_hyp_12 o' z' σ D'
    (fun D h l => mvpoly_poly_submodule_exists_lem_6 K₂ o' z' h_step_hyp_22078 (D.restrictScalars k) h l) h_mem_hyp_1520 hσ
  refine ⟨K₂, inferInstance, inferInstance, inferInstance, inferInstance, i, β₂, z', o', j₀, m', σ,
    A, B, h_step_hyp_50378, h_step_hyp_22078, hB, ho', fun l => ?_, hinj, fun D l => hAB l D⟩
  show (lv o')⁻¹ * lv l * lv o' = lv l
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ ho', one_mul]

end Corollaries.LogCotangent.PolynomialRingsNs1556
