import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.PolynomialRings.PolynomialRingsNs2262MvpolyPolyEq
import Proofs.CoreArithmetic.CoreArithmeticNs3418CoreArithmeticEq
import Proofs.CoreArithmetic.EffectiveFormCoreArithmeticExists
import Proofs.CoreArithmetic.EffectiveFormCoreArithmeticPred2
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints2.PolynomialRingsNs614
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262
open SmoothHypersurfaces.EffectiveForm (IsArtinGaloisExistsPred460 WittSubspaceNs1056 WittSubspaceNs64 ComplexAnalyticNs2 CoreArithmeticNs1474 matrix_linear_eq_lem_128 matrix_linear_mem_of_mvpoly_poly_lem_134)

def ArtinGaloisNs94 {p c : ℕ} (b m : ℕ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ) (v : Fin c → Fin p → Fin p → ℂ) : Prop :=
  (∀ j, matrix_linear_eq_lem_128 (u j) (v j) ≠ 0 ∧ ∀ i, ComplexAnalyticNs2 b τ (u j i) fun a => v j a i) ∧ CoreArithmeticNs1474 b (fun _ : Unit => (0 : ℂ)) (fun j => matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_eq_lem_128 (u j) (v j) ^ m / f) τ (u j) 1) fun _ _ => 0
def coefficientNorm {ι : Type} [Fintype ι] {p c : ℕ} (E b n m : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ) : Prop :=
  PolynomialRingsNs2010 E b m τ u f ∧ IsArtinGaloisExistsPred460 n y f ∧ ∀ i, IsArtinGaloisExistsPred460 n y (τ i) ∧ ∀ j, IsArtinGaloisExistsPred460 n y (u j i)
theorem polynomial_rings_iff_lem_98 {ι : Type} [Fintype ι] (E b n : ℕ) (y : ι → ℂ) :
    (∃ m ≤ b, ∃ p ≤ b, ∃ c ≤ b, ∃ (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ), coefficientNorm E b n m y τ u f) ↔ CoreArithmeticNs1946 E b n y :=
  ⟨fun ⟨m, _, p, _, c, _, h⟩ => ⟨m, p, c, h⟩, fun ⟨m, p, c, τ, u, f, h⟩ => ⟨m, h.1.2.2.2.1, p, h.1.2.1, c, h.1.2.2.1, τ, u, f, h⟩⟩

variable {Γ : CoreArithmeticNs2664} {ι κ : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, InjTypeclass (κ a)] {E b n m p c : Γ.α → ℕ} {f g : Γ.α → ℂ} (K : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206)
include K
theorem polynomial_rings_eq_lem_3386 : WittSubspaceNs282 Γ fun _ => (0 : ℂ) := polynomial_rings_eq_lem_5966 (K.core_arithmetic_eq_lem_20320.2.1 Γ (fun _ => 0) (supp_coeff_eq_lem_16 (0 : ℤ))) fun _ => Int.cast_zero
theorem polynomial_rings_eq_lem_5020 : IsPolynomialRingsEqPred490 Γ fun a (_ : ι a) => (0 : ℂ) := polynomial_rings_eq_lem_3386 K
theorem polynomial_rings_lt_lem_16 (hf : WittSubspaceNs282 Γ f) (hg : WittSubspaceNs282 Γ g) : WittSubspaceNs282 Γ fun a => f a / g a := SmoothHypersurfaces.EffectiveForm.CoreArithmeticNs1234.val_iff_lem_160 (SmoothHypersurfaces.EffectiveForm.det_eq_lem_332 K) hf hg
theorem polynomial_rings_lt_lem_210 (h : PolynomialRingsNs1072 Γ n) : PolynomialRingsNs1076 Γ fun a => 0 < n a := polynomial_rings_eq_lem_78 (le K (IsAbelianHeightsLePred24 1) h) fun _ => Nat.succ_le_iff
theorem polynomial_rings_eq_lem_1906 {x : ∀ a, ι a × κ a → ℂ} (h : IsPolynomialRingsEqPred490 Γ x) {j : ∀ a, κ a} (hj : PolynomialRingsNs280 Γ j) : IsPolynomialRingsEqPred490 Γ fun a l => x a (l, j a) :=
  polynomial_rings_mem_lem_382 K (x := fun a l => x a (l, j a)) fun Δ σ μ l hl => by
    have j' := polynomial_rings_eq_lem_3682 K μ hj
    have q := polynomial_rings_eq_lem_32 K hl j'
    exact (polynomial_rings_eq_lem_126 K μ h q :)
theorem polynomial_rings_eq_lem_2710 {x : ∀ a, Option (ι a) → ℂ} (h : IsPolynomialRingsEqPred490 Γ x) : IsPolynomialRingsEqPred490 Γ fun a => x a ∘ some :=
  polynomial_rings_mem_lem_382 K (x := fun a => x a ∘ some) fun Δ σ μ l hl => by
    have q := polynomial_rings_eq_lem_6412 K hl
    have a := polynomial_rings_eq_lem_126 K μ h q
    exact a
theorem polynomial_rings_eq_lem_5968 (hp : PolynomialRingsNs1072 Γ p) {u : ∀ a, Fin (p a) → ℂ} (hu : IsPolynomialRingsEqPred490 Γ u) {x : ∀ a, Fin (p a) × Fin (p a) → ℂ} (hx : IsPolynomialRingsEqPred490 Γ x) : WittSubspaceNs282 Γ fun a => matrix_linear_eq_lem_128 (u a) fun l i => x a (l, i) :=
  SmoothHypersurfaces.EffectiveForm.CoreArithmeticNs1234.matrix_det_eq_lem_54 K (SmoothHypersurfaces.EffectiveForm.det_eq_lem_332 K) (v := fun a l i => x a (l, i)) hp hu hx
section
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] (t : SchemesCurvesNs588 Γ ι) (t' : SchemesCurvesNs588 Γ κ) (hn : PolynomialRingsNs1072 Γ n) {y : ∀ a, ι a → ℂ} (hy : IsPolynomialRingsEqPred490 Γ y) {x : ∀ a, κ a → ℂ} (hx : IsPolynomialRingsEqPred490 Γ x)
include t t' hn hy hx
theorem polynomial_rings_eq_lem_6124 : PolynomialRingsNs1076 Γ fun a => ∀ w, WittSubspaceNs1056 (n a) (y a) (x a w) :=
  polynomial_rings_exists_lem_342 K t' (Φ := fun a w => WittSubspaceNs1056 (n a) (y a) (x a w)) fun Δ σ μ w hw => by
    have t₁ := polynomial_rings_eq_lem_72 K μ t
    have n₁ := mvpoly_poly_eq_lem_1152 K μ hn
    have y₁ := polynomialRingsDef_562 K μ hy
    have v := polynomial_rings_eq_lem_126 K μ hx hw
    exact (polynomial_rings_eq_lem_2796 K t₁ n₁ y₁ v :)
theorem polynomial_rings_eq_lem_7098 : PolynomialRingsNs1076 Γ fun a => ∀ w, IsArtinGaloisExistsPred460 (n a) (y a) (x a w) :=
  polynomial_rings_exists_lem_342 K t' (Φ := fun a w => IsArtinGaloisExistsPred460 (n a) (y a) (x a w)) fun Δ σ μ w hw => by
    have t₁ := polynomial_rings_eq_lem_72 K μ t
    have n₁ := mvpoly_poly_eq_lem_1152 K μ hn
    have y₁ := polynomialRingsDef_562 K μ hy
    have v := polynomial_rings_eq_lem_126 K μ hx hw
    exact (polynomial_rings_eq_lem_4564 K t₁ n₁ y₁ v :)
end

section
variable (hb : PolynomialRingsNs1072 Γ b) (hm : PolynomialRingsNs1072 Γ m) (hp : PolynomialRingsNs1072 Γ p) (hc : PolynomialRingsNs1072 Γ c) {τ : ∀ a, Fin (p a) → ℂ} (hτ : IsPolynomialRingsEqPred490 Γ τ) {u : ∀ a, Fin (c a) → Fin (p a) → ℂ} (hu : CombinatoricsGraphNs978 Γ u) (hf : WittSubspaceNs282 Γ f)
include hb hm hp hc hτ hu hf
theorem polynomial_rings_eq_lem_6774 {x : ∀ a, Fin (c a) → Fin (p a) × Fin (p a) → ℂ} (hx : CombinatoricsGraphNs978 Γ x) : PolynomialRingsNs1076 Γ fun a => ArtinGaloisNs94 (b a) (m a) (τ a) (u a) (f a) fun j l i => x a j (l, i) := by
  have yp := polynomial_rings_eq_lem_6518 K hp
  have absDef_186 := polynomial_rings_eq_lem_6518 K hc
  have J : IsPolynomialRingsEqPred490 Γ fun a j => matrix_linear_eq_lem_128 (u a j) fun l i => x a j (l, i) :=
    polynomial_rings_mem_lem_382 K (x := fun a j => matrix_linear_eq_lem_128 (u a j) fun l i => x a j (l, i)) fun Δ σ μ j hj => by
      have p₁ := mvpoly_poly_eq_lem_1152 K μ hp
      have u₁ := polynomial_rings_eq_lem_1592 K (polynomial_rings_eq_lem_6344 K μ hu) hj
      have x₁ := polynomial_rings_eq_lem_1592 K (polynomial_rings_eq_lem_6344 K μ hx) hj
      exact (polynomial_rings_eq_lem_5968 K p₁ u₁ x₁ :)
  have a1 : PolynomialRingsNs1076 Γ fun a => ∀ j, (matrix_linear_eq_lem_128 (u a j) fun l i => x a j (l, i)) ≠ 0 ∧ ∀ i, ComplexAnalyticNs2 (b a) (τ a) (u a j i) fun l => x a j (l, i) :=
    polynomial_rings_exists_lem_342 K absDef_186 (Φ := fun a j => (matrix_linear_eq_lem_128 (u a j) fun l i => x a j (l, i)) ≠ 0 ∧ ∀ i, ComplexAnalyticNs2 (b a) (τ a) (u a j i) fun l => x a j (l, i)) fun Δ σ μ j hj => by
      have p₁ := polynomial_rings_eq_lem_72 K μ yp
      have u₁ := polynomial_rings_eq_lem_1592 K (polynomial_rings_eq_lem_6344 K μ hu) hj
      have x₁ := polynomial_rings_eq_lem_1592 K (polynomial_rings_eq_lem_6344 K μ hx) hj
      have mvpoly_poly_eq_lem_1986 := polynomial_rings_eq_lem_2 K (MatrixLinearSizeNs K (polynomial_rings_eq_lem_126 K μ J hj))
      have polynomial_rings_eq_lem_4406 : PolynomialRingsNs1076 Δ fun z => ∀ i, ComplexAnalyticNs2 (b (σ z)) (τ (σ z)) (u (σ z) (j z) i) fun l => x (σ z) (j z) (l, i) :=
        polynomial_rings_exists_lem_342 K p₁ (Φ := fun z i => ComplexAnalyticNs2 (b (σ z)) (τ (σ z)) (u (σ z) (j z) i) fun l => x (σ z) (j z) (l, i)) fun Θ θ μ' i hi => by
          have M := computable_eq_lem_48 K μ μ'
          have p₂ := polynomial_rings_eq_lem_72 K M yp
          have b₂ := mvpoly_poly_eq_lem_1152 K M hb
          have τ₂ := polynomialRingsDef_562 K M hτ
          have tensorLiouvilleDef_56 := polynomial_rings_eq_lem_126 K μ' u₁ hi
          have x₂ := polynomialRingsDef_562 K μ' x₁
          have x₃ := polynomial_rings_eq_lem_1906 K x₂ hi
          exact (polynomial_rings_eq_lem_5422 K p₂ b₂ τ₂ tensorLiouvilleDef_56 x₃ :)
      exact (matrix_linear_eq_lem_6810 K mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 :)
  have yb := matrix_linear_le_lem_2338 K (polynomial_rings_eq_lem_3542 K yp) (polynomial_rings_eq_lem_3542 K (matrix_linear_le_lem_2338 K yp yp))
  have B : IsPolynomialRingsEqPred490 Γ fun a (q : Fin (c a) × (Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)))) =>
      matrix_linear_mem_of_mvpoly_poly_lem_134 ((matrix_linear_eq_lem_128 (u a q.1) fun l i => x a q.1 (l, i)) ^ m a / f a) (τ a) (u a q.1) 1 q.2 :=
    polynomial_rings_mem_lem_382 K (x := fun a (q : Fin (c a) × (Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)))) =>
      matrix_linear_mem_of_mvpoly_poly_lem_134 ((matrix_linear_eq_lem_128 (u a q.1) fun l i => x a q.1 (l, i)) ^ m a / f a) (τ a) (u a q.1) 1 q.2) fun Δ σ μ q hq => by
      have d := (polynomial_rings_iff_lem_404 K).1 hq
      have p₁ := mvpoly_poly_eq_lem_1152 K μ hp
      have m₁ := mvpoly_poly_eq_lem_1152 K μ hm
      have f₁ := polynomial_rings_eq_lem_48 K μ hf
      have τ₁ := polynomialRingsDef_562 K μ hτ
      have u₁ := polynomial_rings_eq_lem_1592 K (polynomial_rings_eq_lem_6344 K μ hu) d.1
      have j₁ := polynomial_rings_eq_lem_126 K μ J d.1
      have s := polynomial_rings_lt_lem_16 K (polynomial_rings_eq_lem_6250 K j₁ m₁) f₁
      have w := SmoothHypersurfaces.EffectiveForm.CoreArithmeticNs1234.abs_lt_lem_418 K (SmoothHypersurfaces.EffectiveForm.det_eq_lem_332 K) p₁ s τ₁ u₁ (polynomial_rings_eq_lem_4400 K)
      have a := polynomial_rings_eq_lem_6170 K w d.2
      exact a
  have a2 := SmoothHypersurfaces.EffectiveForm.core_arithmetic_eq_lem_1020 K (SmoothHypersurfaces.EffectiveForm.det_eq_lem_332 K) (witt_subspace_eq_lem_336 K) Γ (fun _ => Unit) (subsetEqualIndicator K) (fun a => Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a))) b c (fun _ _ => 0)
    (fun a j => matrix_linear_mem_of_mvpoly_poly_lem_134 ((matrix_linear_eq_lem_128 (u a j) fun l i => x a j (l, i)) ^ m a / f a) (τ a) (u a j) 1) (fun _ _ _ => 0) yb hb hc (polynomial_rings_eq_lem_3386 K) B (polynomial_rings_eq_lem_3386 K)
  have a := matrix_linear_eq_lem_6810 K a1 a2
  exact a
theorem polynomial_rings_eq_lem_3334 (hE : PolynomialRingsNs1072 Γ E) : PolynomialRingsNs1076 Γ fun a => PolynomialRingsNs2010 (E a) (b a) (m a) (τ a) (u a) (f a) := by
  have yp := polynomial_rings_eq_lem_6518 K hp
  have absDef_186 := polynomial_rings_eq_lem_6518 K hc
  have a1 : PolynomialRingsNs1076 Γ fun a => ∀ i, τ a i ≠ 0 := polynomial_rings_exists_lem_342 K yp (Φ := fun a i => τ a i ≠ 0) fun Δ σ μ i hi => (polynomial_rings_eq_lem_2 K (MatrixLinearSizeNs K (polynomial_rings_eq_lem_126 K μ hτ hi)) :)
  have a2 : PolynomialRingsNs1076 Γ fun a => ∃ v, ArtinGaloisNs94 (b a) (m a) (τ a) (u a) (f a) v := by
    refine polynomial_rings_eq_lem_78 (polynomial_rings_exists_lem_846 K (polynomial_rings_eq_lem_5946 K yp yp) absDef_186 (Φ := fun a x => ArtinGaloisNs94 (b a) (m a) (τ a) (u a) (f a) fun j l i => x j (l, i)) fun Δ σ μ x hx => ?_)
      fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨v, h⟩ => ⟨fun j q => v j q.1 q.2, h⟩⟩
    have b₁ := mvpoly_poly_eq_lem_1152 K μ hb
    have m₁ := mvpoly_poly_eq_lem_1152 K μ hm
    have p₁ := mvpoly_poly_eq_lem_1152 K μ hp
    have c₁ := mvpoly_poly_eq_lem_1152 K μ hc
    have τ₁ := polynomialRingsDef_562 K μ hτ
    have u₁ := polynomial_rings_eq_lem_6344 K μ hu
    have f₁ := polynomial_rings_eq_lem_48 K μ hf
    have a := polynomial_rings_eq_lem_6774 K b₁ m₁ p₁ c₁ τ₁ u₁ f₁ hx
    exact a
  have a := matrix_linear_eq_lem_6810 K (polynomial_rings_lt_lem_210 K hp) (matrix_linear_eq_lem_6810 K (le K hp hb) (matrix_linear_eq_lem_6810 K (le K hc hb) (matrix_linear_eq_lem_6810 K (le K hm hb) (matrix_linear_eq_lem_6810 K (polynomial_rings_eq_lem_4142 K yp hE hτ) (matrix_linear_eq_lem_6810 K (polynomial_rings_eq_lem_2 K (MatrixLinearSizeNs K hf)) (matrix_linear_eq_lem_6810 K a1 a2))))))
  exact a
theorem polynomial_rings_eq_lem_3054 [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι) (hE : PolynomialRingsNs1072 Γ E) (hn : PolynomialRingsNs1072 Γ n) {y : ∀ a, ι a → ℂ} (hy : IsPolynomialRingsEqPred490 Γ y) :
    PolynomialRingsNs1076 Γ fun a => coefficientNorm (E a) (b a) (n a) (m a) (y a) (τ a) (u a) (f a) := by
  have yp := polynomial_rings_eq_lem_6518 K hp
  have h_eq_hyp_6448 := polynomial_rings_eq_lem_5946 K (polynomial_rings_eq_lem_6518 K hc) yp
  have a1 := polynomial_rings_eq_lem_3334 K hb hm hp hc hτ hu hf hE
  have a2 := polynomial_rings_eq_lem_4564 K t hn hy hf
  have a3 := polynomial_rings_eq_lem_7098 K t yp hn hy hτ
  have polynomial_rings_le_lem_1128 := polynomial_rings_eq_lem_7098 K t h_eq_hyp_6448 hn hy (x := fun a q => u a q.1 q.2) hu
  exact polynomial_rings_eq_lem_78 (matrix_linear_eq_lem_6810 K a1 (matrix_linear_eq_lem_6810 K a2 (matrix_linear_eq_lem_6810 K a3 polynomial_rings_le_lem_1128))) fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h i => ⟨h.1 i, fun j => h.2 (j, i)⟩, fun h => ⟨fun i => (h i).1, fun q => (h q.2).2 q.1⟩⟩
end

theorem polynomial_rings_eq_lem_5914 [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι) (hE : PolynomialRingsNs1072 Γ E) (hb : PolynomialRingsNs1072 Γ b) (hn : PolynomialRingsNs1072 Γ n) {y : ∀ a, ι a → ℂ} (hy : IsPolynomialRingsEqPred490 Γ y) :
    PolynomialRingsNs1076 Γ fun a => CoreArithmeticNs1946 (E a) (b a) (n a) (y a) := by
  refine polynomial_rings_eq_lem_78 ?_ fun a => polynomial_rings_iff_lem_98 (E a) (b a) (n a) (y a)
  refine polynomial_rings_exists_lem_118 K hb fun Δ₁ σ₁ m₁ m hm => ?_
  have b₁ := mvpoly_poly_eq_lem_1152 K m₁ hb
  refine polynomial_rings_exists_lem_118 K b₁ fun Δ₂ σ₂ m₂ p hp => ?_
  have b₂ := mvpoly_poly_eq_lem_1152 K m₂ b₁
  refine polynomial_rings_exists_lem_118 K b₂ fun h_step_hyp_23270 σ₃ m₃ c hc => ?_
  have p₃ := mvpoly_poly_eq_lem_1152 K m₃ hp
  have y₃ := polynomial_rings_eq_lem_6518 K p₃
  refine artin_galois_iff_of_mvpoly_poly_lem_62 K y₃ fun h_step_hyp_24888 σ₄ m₄ τ hτ => ?_
  have y₄ := polynomial_rings_eq_lem_72 K m₄ y₃
  have c₄ := polynomial_rings_eq_lem_72 K m₄ (polynomial_rings_eq_lem_6518 K hc)
  refine polynomial_rings_exists_lem_846 K y₄ c₄ fun h_step_hyp_5900 σ₅ h_eq_hyp_8108 u hu => ?_
  refine polynomial_rings_exists_lem_512 K fun Δ σ h_eq_hyp_3154 f hf => ?_
  have M₅ := computable_eq_lem_48 K h_eq_hyp_8108 h_eq_hyp_3154
  have M₄ := computable_eq_lem_48 K m₄ M₅
  have M₃ := computable_eq_lem_48 K m₃ M₄
  have M₂ := computable_eq_lem_48 K m₂ M₃
  have M := computable_eq_lem_48 K m₁ M₂
  have b' := mvpoly_poly_eq_lem_1152 K M hb
  have m' := mvpoly_poly_eq_lem_1152 K M₂ hm
  have p' := mvpoly_poly_eq_lem_1152 K M₃ hp
  have c' := mvpoly_poly_eq_lem_1152 K M₄ hc
  have τ' := polynomialRingsDef_562 K M₅ hτ
  have u' := polynomial_rings_eq_lem_6344 K h_eq_hyp_3154 hu
  have t' := polynomial_rings_eq_lem_72 K M t
  have E' := mvpoly_poly_eq_lem_1152 K M hE
  have n' := mvpoly_poly_eq_lem_1152 K M hn
  have y' := polynomialRingsDef_562 K M hy
  have a := polynomial_rings_eq_lem_3054 K b' m' p' c' τ' u' hf t' E' n' y'
  exact a
end UniformPoints2.PolynomialRingsNs614

theorem UniformPoints2.PolynomialRingsNs614.polynomial_rings_eq_lem_5954 (matrix_linear_eq_lem_7804 : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206) : UniformPoints2.IsPolynomialRingsEqPred1440 := fun _ _ _ _ t _ _ _ _ hE hb hn hy => UniformPoints2.PolynomialRingsNs614.polynomial_rings_eq_lem_5914 matrix_linear_eq_lem_7804 t hE hb hn hy
