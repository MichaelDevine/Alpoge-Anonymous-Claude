import Proofs.ComplexAnalytic.PolynomialRingsNs328TensorRestricts

set_option autoImplicit false
noncomputable section
namespace MixedShimura.N
open Matrix Complex Filter Topology PureShimura PureShimura.N PureShimura.N.CoreArithmeticNs322 MvPolynomial
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122)
open MatrixLinearNs2372.Count2 (polynomial_rings_eq_lem_5644 matrix_linear_prop_of_mvpoly_poly_lem_16 Germ IsMvpolyPolyAbsExistsPred20)
open PureShimura.N.PolynomialRingsNs328 (polynomialRingsDef_854 IsConvexMeasureExistsPred2)
open PureShimura.N.CoreArithmeticNs2508 (complexAnalyticDef_2)

section
variable {A W Φ : Type} (ε : ℝ) (H : Φ → ℝ → A → W → Prop) (Res : Φ → A → W → Prop)
def MatrixLinearNs2450 (𝔊 : Set (A × W)) : Prop := ∃ C : ℝ, ∀ (f : Φ) (T : ℝ) (S : Finset A) (v : A → W), 1 ≤ T →
  (∀ p ∈ S, (p, v p) ∈ 𝔊 ∧ H f T p (v p)) → C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Res f p (v p')
variable {ε H Res}
theorem MatrixLinearNs2450.SchemesCurvesNs32 {n : Type} [Fintype n] {𝔊 : n → Set (A × W)} (h : ∀ i, MatrixLinearNs2450 ε H Res (𝔊 i)) {h_step_hyp_57518 : Set (A × W)}
    (hc : ∀ p ∈ h_step_hyp_57518, ∃ i, p ∈ 𝔊 i) : MatrixLinearNs2450 ε H Res h_step_hyp_57518 := by
  classical
  choose C hC using h
  refine ⟨∑ i, C i, fun f X S v hX hS hcard => ?_⟩
  have a1 : S.card ≤ ∑ i, (S.filter fun p => (p, v p) ∈ 𝔊 i).card := by
    refine le_trans (Finset.card_le_card fun p hp => ?_) Finset.card_biUnion_le
    obtain ⟨i, hi⟩ := hc _ (hS p hp).1
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  have a2 : ∑ i, C i * X ^ ε < ∑ i, ((S.filter fun p => (p, v p) ∈ 𝔊 i).card : ℝ) := by
    rw [← Finset.sum_mul]
    exact hcard.trans_le (by exact_mod_cast a1)
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt a2
  obtain ⟨p, hp, p', hp', hD⟩ := hC i f X _ v hX (fun p hp =>
    ⟨(Finset.mem_filter.1 hp).2, (hS p (Finset.mem_filter.1 hp).1).2⟩) hi
  exact ⟨p, (Finset.mem_filter.1 hp).1, p', (Finset.mem_filter.1 hp').1, hD⟩
end

section
variable {X σ κ : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {φ : X → σ → ℂ}
theorem mvpoly_poly_abs_mem_lem_16 (h : MatrixLinearNs2564 𝓡 φ) (P : MvPolynomial σ ℂ) : (fun x => eval (φ x) P) ∈ 𝓡 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact 𝓡.algebraMap_mem c
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact mul_mem hp (h i)
theorem polynomial_rings_mem_lem_50 [Fintype σ] (h : MatrixLinearNs2564 𝓡 φ) (A : (σ → ℂ) →ₗ[ℂ] κ → ℂ) : MatrixLinearNs2564 𝓡 fun x => A (φ x) := by
  classical
  simpa only [← A.pi_apply_eq_sum_univ] using h.artin_galois_eq_lem_88 fun i => A fun j => if i = j then 1 else 0
theorem mvpoly_poly_mem_lem_222 (i : σ) : (fun x => x i) ∈ polynomialRingsDef_854 σ := ⟨MvPolynomial.X i, fun _ => eval_X _⟩
variable (𝓡) in
def ArtinGaloisNs40 (Q : X → Prop) : Prop := ∃ (L : Type) (_ : Fintype L) (f : X → L → ℂ), MatrixLinearNs2564 𝓡 f ∧ ∀ x, Q x ↔ ∀ l, f x l = 0
theorem ArtinGaloisNs40.core_arithmetic_eq_lem_264 {Q Q' : X → Prop} (h : ArtinGaloisNs40 𝓡 Q) (h' : ArtinGaloisNs40 𝓡 Q') : ArtinGaloisNs40 𝓡 fun x => Q x ∧ Q' x :=
  let ⟨_, _, f, a, b⟩ := h
  let ⟨_, _, f', a', b'⟩ := h'
  ⟨_, inferInstance, fun x => Sum.elim (f x) (f' x), Sum.rec a a', fun x => (and_congr (b x) (b' x)).trans
    (Sum.forall (p := fun l => Sum.elim (f x) (f' x) l = 0)).symm⟩
theorem matrix_eq_zero_lem_244 [Fintype κ] {A : X → Matrix κ κ ℂ} (h : PolynomialRingsRingNs 𝓡 A) : ArtinGaloisNs40 𝓡 fun x => A x = 0 :=
  ⟨κ × κ, inferInstance, fun x e => A x e.1 e.2, fun e => h e.1 e.2, fun x => Matrix.ext_iff.symm.trans
    (Prod.forall (p := fun e => A x e.1 e.2 = 0)).symm⟩
theorem polynomial_rings_eq_lem_5408 {D : PolynomialRingsNs280} {v : X → CoreArithmeticNs1920 D.n ℂ} (h : PolynomialRingsRingNs 𝓡 v) (x₀ : IsPolynomialRingsEqPred490 D.n ℝ) : ArtinGaloisNs40 𝓡 fun x => D.WittSubspacePointsNs4 (v x) x₀ :=
  (matrix_eq_zero_lem_244 (((PolynomialRingsRingNs.const _).mul h).mul (PolynomialRingsRingNs.const _))).core_arithmetic_eq_lem_264 (matrix_eq_zero_lem_244 (((PolynomialRingsRingNs.const _).mul h).mul (PolynomialRingsRingNs.const _)))
theorem polynomial_rings_eq_lem_342 {D : PolynomialRingsNs280} {v : X → CoreArithmeticNs1920 D.n ℂ} (h : PolynomialRingsRingNs 𝓡 v) : PolynomialRingsRingNs 𝓡 fun x => complexAnalyticDef_2 (v x) := ((PolynomialRingsRingNs.const _).mul h.mvpoly_poly_eq_lem_4).mul (PolynomialRingsRingNs.const _)
end

variable {K : ℕ} {κ : Type}
def IsPolynomialRingsMemPred8 (x : κ → ℂ) : Prop := ∀ k, x k ∈ (⊥ : Subring ℂ)
def IsMvpolyPolyNeZeroPred28 (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) : Prop := ∀ ζ, IsPolynomialRingsMemPred8 ζ → IsPolynomialRingsMemPred8 (A ζ)
def matrixDef_502 (A : κ → Fin K → ℤ) : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ := (Matrix.of fun k j => (A k j : ℂ)).mulVecLin
theorem polynomial_rings_eq_lem_4724 (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : matrixDef_502 A s = matrix_linear_prop_of_mvpoly_poly_lem_16 A s := rfl
theorem sum_mem_lem_2138 (A : κ → Fin K → ℤ) : IsMvpolyPolyNeZeroPred28 (matrixDef_502 A) := fun ζ h k =>
  show ∑ j, (A k j : ℂ) * ζ j ∈ _ from sum_mem fun j _ => mul_mem (intCast_mem _ _) (h j)
theorem polynomial_rings_eq_lem_5894 (j : Fin K) : IsPolynomialRingsMemPred8 (Pi.single j 1) := fun i => by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
def Box (c : ℝ) (ζ : Fin K → ℂ) : Prop := ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c

theorem mvpoly_poly_prop_lem_134 (h0 : IsMvpolyPolyAbsExistsPred20) (δ : ℕ) {ι α : Type} (κ β : Type) [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    {F : (Fin K → ℂ) → α → ℂ} {𝔉 : Set (Fin K → ℂ)} {c : ℝ} (box : ∀ ζ ∈ 𝔉, Box c ζ)
    (matrix_linear_eq_lem_6810 : ∀ q ∈ closure (polynomial_rings_eq_lem_5644 '' 𝔉), MatrixLinearNs2564 (coreArithmeticDef_1116 q) F) {PolynomialRingsNs756 : (ι → ℂ) → (Fin K → ℂ) → Prop}
    (hR : ArtinGaloisNs40 (polynomialRingsDef_854 (ι ⊕ Fin K)) fun x => PolynomialRingsNs756 (fun e => x (.inl e)) fun j => x (.inr j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (Fin K → ℂ)) (v : (Fin K → ℂ) → ι → ℤ) (f : β → MvPolynomial α ℂ), 1 ≤ T →
      (∀ k, (f k).totalDegree ≤ δ) →
      (∀ p ∈ S, p ∈ 𝔉 ∧ (∀ k, eval (F (polynomial_rings_eq_lem_5644 p)) (f k) = 0) ∧ PolynomialRingsNs756 (fun e => v p e) p ∧ ∀ e, |(v p e : ℝ)| ≤ T) →
      (∀ p' ∈ S, ∃ A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ, IsMvpolyPolyNeZeroPred28 A ∧ (∀ j k, ‖A (Pi.single j 1) k‖ ≤ T) ∧
        (∀ s ζ, A s = 0 → PolynomialRingsNs756 (fun e => v p' e) ζ → PolynomialRingsNs756 (fun e => v p' e) (ζ + s)) ∧
        ∀ p ∈ S, PolynomialRingsNs756 (fun e => v p' e) p → ∀ k, ‖A p k‖ ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Germ (fun d ζ => (∀ k, eval (F (polynomial_rings_eq_lem_5644 ζ)) (f k) = 0) ∧ PolynomialRingsNs756 d ζ) (v p') p := by
  classical
  obtain ⟨L, _, r, r1, r2⟩ := hR
  choose R hR using r1
  obtain rfl : PolynomialRingsNs756 = MatrixLinearNs2372.Count2.MatrixLinearNs100 R := funext fun d => funext fun ζ => propext ((r2 (Sum.elim d ζ)).trans
    (forall_congr' fun l => Eq.congr_left (hR l _).symm))
  let J : Finset (α →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => δ)
  obtain ⟨C, hC⟩ := h0 K (Finset.univ.sup fun l => (R l).totalDegree) ι L κ J β (fun b x => ∏ k, F x k ^ b.1 k) 𝔉 c box
    (fun q hq b => Finset.analyticAt_fun_prod _ fun k _ => AnalyticAt.fun_pow (matrix_linear_eq_lem_6810 q hq k) _) ε hε
  refine ⟨C, fun T S v f hT hf hS hA hc => ?_⟩
  have hE : ∀ ζ, (∀ k, eval (F (polynomial_rings_eq_lem_5644 ζ)) (f k) = 0) ↔ MatrixLinearNs2372.Count2.ComplexAnalyticNs60 (fun (b : J) x => ∏ k, F x k ^ b.1 k)
      (fun k b => (f k).coeff b.1) ζ := fun ζ => forall_congr' fun k => by
    rw [eval_eq', Finset.sum_subset (s₂ := J) (fun b hb => Finset.mem_Iic.2 fun i =>
      ((monomial_le_degreeOf i hb).trans (degreeOf_le_totalDegree _ i)).trans (hf k))
      (fun b _ hb => by rw [notMem_support_iff.1 hb, zero_mul]), ← Finset.sum_coe_sort J]
  simp only [hE] at hS ⊢
  refine hC T S v _ R hT (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l)) hS
    (fun p' hp' => ?_) hc
  obtain ⟨A, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := hA p' hp'
  choose B hB using fun k j => Subring.mem_bot.1 (a1 _ (polynomial_rings_eq_lem_5894 j) k)
  obtain rfl : A = matrixDef_502 B := LinearMap.pi_ext' fun j => LinearMap.ext_ring (funext fun k => by simpa [matrixDef_502] using (hB k j).symm)
  exact ⟨B, fun k j => by simpa [← hB] using a2 j k, a3, fun p hp h =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 (polynomial_rings_le_lem_1128 p hp h)⟩

structure PolynomialRingsStruct334 {G : ℕ} {α : Type} (θ : ArtinGaloisNs1088 G → α → ℂ) (Λ : (Fin K → ℂ) →ₗ[ℂ] ArtinGaloisNs1088 G) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (c₀ : κ → ℂ)
    (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (F : (Fin K → ℂ) → α → ℂ) : Prop where
  int : (∀ ζ, IsPolynomialRingsMemPred8 ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ IsMvpolyPolyNeZeroPred28 A
  IsMatrixSumEqPred2 : ∀ ζ, (Λ ζ).IsSymm
  inj : Set.InjOn Λ {ζ | A ζ = c₀}
  box : ∀ ζ ∈ 𝔉, A ζ = c₀ ∧ Box c ζ
  par : ∀ ζ, ConvexMeasureNs1122 (F (polynomial_rings_eq_lem_5644 ζ)) (θ (Λ ζ))
  matrix_linear_eq_lem_6810 : ∀ q ∈ closure (polynomial_rings_eq_lem_5644 '' 𝔉), MatrixLinearNs2564 (coreArithmeticDef_1116 q) F
def abelianHeightsDef_240 {G : ℕ} {α : Type} (θ : ArtinGaloisNs1088 G → α → ℂ) (𝔊 : Set (ArtinGaloisNs1088 G)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ), ∃ Λ A c₀ 𝔉 c F,
  PolynomialRingsStruct334 (K := K) (κ := κ) θ Λ A c₀ 𝔉 c F ∧ 𝔊 ⊆ Λ '' 𝔉
structure PolynomialRingsStruct154 {D : PolynomialRingsNs280} {α : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → α → ℂ) (x₀ : IsPolynomialRingsEqPred490 D.n ℝ) (G : (Fin K → ℂ) → CoreArithmeticNs1920 D.n ℂ)
    (Z : (Fin K → ℂ) →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (𝔉 : Set (Fin K → ℂ)) (c : ℝ)
    (F : (Fin K → ℂ) → α → ℂ) : Prop where
  mem : x₀ ∈ D.X
  int : IsMvpolyPolyNeZeroPred28 Z ∧ IsMvpolyPolyNeZeroPred28 A
  pm : ∀ (X : Type) (𝓡 : Subalgebra ℂ (X → ℂ)) ζ, MatrixLinearNs2564 𝓡 ζ → PolynomialRingsRingNs 𝓡 fun x => G (ζ x)
  aut : ∀ ζ, MatrixLinearNs34 D (G ζ)
  add : ∀ ζ s, A s = 0 → G (ζ + s) = D.e2 (Z s) * G ζ
  box : ∀ ζ ∈ 𝔉, Box c ζ ∧ (∀ k, ‖A ζ k‖ ≤ c) ∧ ‖Z ζ + (2 * I) • mvpoly_poly_eq_lem_10 (IsConvexMeasureExistsPred2 (G ζ) x₀)‖ ≤ c ∧ IsTensorLiouvilleMemPred2 D (G ζ) x₀ (IsConvexMeasureExistsPred2 (G ζ) x₀)
  loc : ∀ p ∈ 𝔉, ∀ᶠ ζ in 𝓝 p, (IsTensorLiouvilleMemPred2 D (G ζ) x₀ (IsConvexMeasureExistsPred2 (G p) x₀) → ζ = p) ∧ ∀ y, IsTensorLiouvilleMemPred2 D (G ζ) x₀ y → ConvexMeasureNs1122 (F (polynomial_rings_eq_lem_5644 ζ)) (θ y)
  matrix_linear_eq_lem_6810 : ∀ q ∈ closure (polynomial_rings_eq_lem_5644 '' 𝔉), MatrixLinearNs2564 (coreArithmeticDef_1116 q) F
def ArtinGaloisNs78 {D : PolynomialRingsNs280} {α : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → α → ℂ) (𝔊 : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ),
  ∃ x₀ G Z A 𝔉 c F, PolynomialRingsStruct154 (K := K) (κ := κ) θ x₀ G Z A 𝔉 c F ∧ 𝔊 ⊆ (fun ζ => IsConvexMeasureExistsPred2 (G ζ) x₀) '' 𝔉
end MixedShimura.N
