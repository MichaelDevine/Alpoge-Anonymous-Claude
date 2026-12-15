import Proofs.ArtinGalois.MatrixLinearNs796LocArtinGaloisLoc
import Proofs.MatrixLinear.MatrixLinearNs796CombinatoricsGraphEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open Matrix Complex MatrixLinearNs2372 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

def core_arithmetic_eq_lem_13294 {C A : Type} [Inv A] (ζ : A) (u p q : C → A) : Option (Fin 4 × C) → A :=
  fun o => o.elim ζ fun i => ![u, fun c => (u c)⁻¹, p, q] i.1 i.2
theorem artin_galois_prop_lem_2140 {C A : Type} [Inv A] {ζ : A} {u p q : C → A} (P : A → Prop) (a : P ζ) (b : ∀ c, P (u c) ∧ P (u c)⁻¹)
    (c : ∀ c, P (p c)) (d : ∀ c, P (q c)) (i) : P (core_arithmetic_eq_lem_13294 ζ u p q i) := by
  rcases i with _ | ⟨i, e⟩
  · exact a
  · fin_cases i
    exacts [(b e).1, (b e).2, c e, d e]
theorem artin_galois_eq_lem_7654 {C A B : Type} [Inv A] [Inv B] (f : A → B) (h : ∀ x, f x⁻¹ = (f x)⁻¹) (ζ : A) (u p q : C → A) :
    (fun i => f (core_arithmetic_eq_lem_13294 ζ u p q i)) = core_arithmetic_eq_lem_13294 (f ζ) (fun c => f (u c)) (fun c => f (p c)) fun c => f (q c) := by
  funext i
  rcases i with _ | ⟨i, e⟩
  · rfl
  · fin_cases i
    exacts [rfl, h _, rfl, rfl]

theorem IsMultiplicativeSpectrumPoint.one' {k ν C : Type} [Field k] [Fintype C] [Nonempty C] {v : AbsoluteValue k ℝ} {ρ : ℕ} {row : ν → Fin ρ → k}
    {wt : ν → ℝ} {Q : Set ν} {b : ℝ} {r : Fin ρ → k} (h0 : 0 ≤ b) (h : ∃ j, j ∈ Q ∧ r = row j ∧ wt j ≤ b) :
    IsMultiplicativeSpectrumPoint v row wt Q C b r := by
  obtain ⟨j, a, rfl, c⟩ := h
  exact IsMultiplicativeSpectrumPoint.mvpoly_poly_eq_lem (Classical.arbitrary C) a c h0

structure ArtinGaloisNs2300 (S : ArtinGaloisNs1188) (O C X : Type) where
  k₀ : Subfield S.G
  x : O → C → PolynomialRingsNs1248 S
  l : X → PolynomialRingsNs1248 S
  e : X → O → ℤ
  c₀ : O → C
  ζ : PolynomialRingsNs1248 S
  u : C → PolynomialRingsNs1248 S
  A : O → C → C → PolynomialRingsNs1248 S
  W : C → MvPolynomial (Option (Fin 4 × C)) ℚ
  schemes_curves_prop_lem_1272 : ℕ → ValuationSubring ℂ → Prop
  w : ℕ → ℝ
  Rel : ∀ m, O → (C → S.k m) → (C → C → S.k m) → Prop
namespace ArtinGaloisNs2300
variable {S : ArtinGaloisNs1188} {O C X : Type} [Fintype O] [Fintype C] [Fintype X] (D : ArtinGaloisNs2300 S O C X)
abbrev PolynomialRingsNs448 := Derivation D.k₀ S.G S.G
def gen : (O × C) ⊕ X → S.G := Sum.elim (fun p => matrixLinearDef_1192 S (D.x p.1 p.2)) fun χ => matrixLinearDef_1192 S (D.l χ)
def K : IntermediateField D.k₀ S.G := IntermediateField.adjoin D.k₀ (Set.range D.gen)
def artin_galois_eq_lem_88 (χ : X) (c : O → C) : PolynomialRingsNs1248 S := D.l χ * ∏ o, D.x o (c o) ^ D.e χ o
def towerBound (δ : D.PolynomialRingsNs448) (o : O) (b : C) : S.G := ∑ c, matrixLinearDef_1192 S (D.A o b c) * δ (matrixLinearDef_1192 S (D.x o c))
def MatrixLinearNs258 (δ : D.PolynomialRingsNs448) (o : O) (c : C) : S.G :=
  aeval (core_arithmetic_eq_lem_13294 (matrixLinearDef_1192 S D.ζ) (fun e => matrixLinearDef_1192 S (D.u e)) (D.towerBound δ o) fun c' => matrixLinearDef_1192 S (D.x o c' / D.x o c)) (D.W c)
def matrixDef_2 (δ : D.PolynomialRingsNs448) (a : PolynomialRingsNs1248 S) : S.G := (matrixLinearDef_1192 S a)⁻¹ * δ (matrixLinearDef_1192 S a)
def absDef_14 (δ : D.PolynomialRingsNs448) (χ : X) : S.G := δ (D.matrixDef_2 δ (D.l χ)) - ∑ o, D.e χ o * D.MatrixLinearNs258 δ o (D.c₀ o)
structure ConvexMeasureSitesNs2 : Prop where
  o : ↑D.k₀ = S.o
  alg : ∀ x, IsAlgebraic D.k₀ (matrixLinearDef_1192 S x) → matrixLinearDef_1192 S x ∈ D.k₀
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ a ∈ D.K, a ∈ S.CoreArithmeticNs16
  pos : ∃ j, D.gen j ∉ D.k₀
  one : ∀ o, D.x o (D.c₀ o) = 1
  nz : ∀ o c m m', D.x o c m ≠ 0 → D.x o c m' ≠ 0
  artin_galois_eq_lem_7742 : ∀ χ m, D.l χ m ≠ 0
  IsAbelianHeightsLePred24 : matrixLinearDef_1192 S D.ζ ∈ D.k₀ ∧ ∀ c, matrixLinearDef_1192 S (D.u c) ∈ D.k₀
  wt : (∀ m, @ConvexMeasureNs1494 (S.k m) (S.sum_exists_of_lin_indep_lem m) (D.schemes_curves_prop_lem_1272 m) (D.w m)) ∧ Tendsto (fun m => D.w m / S.h m) S.𝒰 (𝓝 0)
  mvpolyPolyDef_950 : ∃ 𝒟 : O → C → C → S.G, (∀ o c b, 𝒟 o c b ∈ D.K) ∧ ∀ (δ : D.PolynomialRingsNs448) o c, δ (matrixLinearDef_1192 S (D.x o c)) = ∑ b, 𝒟 o c b * D.towerBound δ o b
  core_arithmetic_eq_lem_9840 : ∀ δ : D.PolynomialRingsNs448, (∀ o b, δ (D.towerBound δ o b) = 0) → ∀ o c, D.x o c 0 ≠ 0 →
    δ (D.matrixDef_2 δ (D.x o c)) = D.MatrixLinearNs258 δ o c - D.MatrixLinearNs258 δ o (D.c₀ o)
  prop_fld_1170 : ∀ (δ : D.PolynomialRingsNs448) o (ω : C → PolynomialRingsNs1248 S) (d : C → C → PolynomialRingsNs1248 S), (∀ b, matrixLinearDef_1192 S (ω b) = D.towerBound δ o b) →
    (∀ c c', matrixLinearDef_1192 S (d c c') = δ (matrixLinearDef_1192 S (D.x o c' / D.x o c))) → ∀ᶠ m in (S.𝒰 : Filter ℕ), D.Rel m o (ω · m) fun c c' => d c c' m
  prop_fld_1392 : ∃ n : ℕ, ∀ m (v : AbsoluteValue (S.k m) ℝ) E o c, ArtinGaloisLocNs v E → v 2⁻¹ ≤ E → (∀ e, v (D.u e m) ≤ E ∧ v (D.u e m)⁻¹ ≤ E) →
    D.x o c m ≠ 0 → (∀ c', v (D.x o c' m / D.x o c m) ≤ 1) → ∃ A : C → C → S.k m, (∀ b c', v (A b c') ≤ E ^ n) ∧
      ∀ ω d, D.Rel m o ω d → ∀ b, ω b = ∑ c', A b c' * d c c'
  tor : ∀ m (v : AbsoluteValue (S.k m) ℝ) (c : O → C) χ (V : ValuationSubring ℂ),
    (∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1) → (∀ p : S.k m, (p : ℂ) ∈ V ↔ v p ≤ 1) →
      ¬ D.schemes_curves_prop_lem_1272 m V → v (D.artin_galois_eq_lem_88 χ c m) = 1
abbrev ArtinGaloisStruct252 (O C X Φ : Type) := (O × C × C) ⊕ (X × (O → C)) ⊕ Φ
def lin_indep_exists_lem {Φ : Type} (φ : Φ → PolynomialRingsNs1248 S) : ArtinGaloisStruct252 O C X Φ → PolynomialRingsNs1248 S :=
  Sum.elim (fun p => D.x p.1 p.2.2 / D.x p.1 p.2.1) (Sum.elim (fun p => D.artin_galois_eq_lem_88 p.1 p.2) φ)
def MatrixLinearNs2008 {Φ k : Type} [Field k] {ρ : ℕ} (v : AbsoluteValue k ℝ) (ω : Fin ρ → O → C → k) (ξ : ArtinGaloisStruct252 O C X Φ → k)
    (d : Fin ρ → ArtinGaloisStruct252 O C X Φ → k) (c : O → C) (r : Fin ρ → k) (b : ℝ) : Prop := 1 ≤ b ∧
  ((∃ o e, r = fun i => ω i o e) ∨ (∃ χ, r = fun i => (ξ (.inr (.inl (χ, c))))⁻¹ * d i (.inr (.inl (χ, c)))) ∨
    ∃ f, r = (fun i => d i (.inr (.inr f))) ∧ max 1 (v (ξ (.inr (.inr f)))) ^ 2 ≤ b)
variable {D}
omit [Fintype O] [Fintype C] [Fintype X] in
theorem IsNormNormLePred (δ : D.PolynomialRingsNs448) {a : S.G} (h : a ∈ D.k₀) : δ a = 0 := δ.map_algebraMap ⟨a, h⟩
omit [Fintype O] [Fintype C] [Fintype X] in
theorem sumDef_530 (δ : D.PolynomialRingsNs448) (e : ℤ) (a : S.G) : δ (e * a) = e * δ a := by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
omit [Fintype O] [Fintype C] [Fintype X] in
theorem matrix_linear_mem_lem_1694 (q : ℚ) : algebraMap ℚ S.G q ∈ D.k₀ := by
  rw [eq_ratCast]
  exact SubfieldClass.ratCast_mem _ q

theorem prod_mem_lem_188 (χ : X) (c : O → C) : matrixLinearDef_1192 S (D.artin_galois_eq_lem_88 χ c) = matrixLinearDef_1192 S (D.l χ) * ∏ o, matrixLinearDef_1192 S (D.x o (c o)) ^ D.e χ o := by
  simp only [artin_galois_eq_lem_88, map_mul, map_prod, abs_iff_lem_206]
theorem matrix_linear_eventually_of_ideal_lem (j) : D.gen j ∈ D.K := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
theorem deg_mem_of_nat_deg_lem {Φ : Type} {φ : Φ → PolynomialRingsNs1248 S} (h : ∀ f, matrixLinearDef_1192 S (φ f) ∈ D.K) (j) : matrixLinearDef_1192 S (D.lin_indep_exists_lem φ j) ∈ D.K := by
  rcases j with ⟨o, c, c'⟩ | ⟨χ, c⟩ | f
  · exact (artin_galois_eq_lem_10302 _ _).symm ▸ div_mem (matrix_linear_eventually_of_ideal_lem (.inl (o, c'))) (matrix_linear_eventually_of_ideal_lem (.inl (o, c)))
  · exact (prod_mem_lem_188 χ c).symm ▸ mul_mem (matrix_linear_eventually_of_ideal_lem (.inr χ)) (prod_mem fun o _ => zpow_mem (matrix_linear_eventually_of_ideal_lem (.inl (o, c o))) _)
  · exact h f
theorem ConvexMeasureSitesNs2.artin_galois_exists_lem_934 (hD : D.ConvexMeasureSitesNs2) (χ : X) : D.artin_galois_eq_lem_88 χ D.c₀ = D.l χ := by simp [artin_galois_eq_lem_88, hD.one]
theorem ConvexMeasureSitesNs2.rep (hD : D.ConvexMeasureSitesNs2) {a : S.G} (h : a ∈ D.K) : ∃ z, matrixLinearDef_1192 S z = a :=
  let ⟨z, _, e, _⟩ := hD.matrix_linear_mem_of_mvpoly_poly_lem_134 a h
  ⟨z, e.symm⟩
theorem ConvexMeasureSitesNs2.sum_eq_lem_874 (hD : D.ConvexMeasureSitesNs2) (δ : D.PolynomialRingsNs448) (χ : X) {c : O → C} (hc : ∀ o, D.x o (c o) 0 ≠ 0) :
    D.matrixDef_2 δ (D.artin_galois_eq_lem_88 χ c) = D.matrixDef_2 δ (D.l χ) + ∑ o, D.e χ o * D.matrixDef_2 δ (D.x o (c o)) := by
  simp only [matrixDef_2, prod_mem_lem_188]
  exact primeDef_174 δ _ _ _ (fun o => tendsto_iff_lem_18.2 (.of_forall fun m => hD.nz _ _ _ _ (hc o))) (tendsto_iff_lem_18.2 (.of_forall (hD.artin_galois_eq_lem_7742 χ)))
theorem ConvexMeasureSitesNs2.abelian_heights_eq_lem_8 (hD : D.ConvexMeasureSitesNs2) {ρ : ℕ} (δ : Fin ρ → D.PolynomialRingsNs448) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) {Φ : Type} {φ : Φ → PolynomialRingsNs1248 S}
    (h : ∀ f, matrixLinearDef_1192 S (φ f) ∈ D.K) : ∃ (d : Fin ρ → ArtinGaloisStruct252 O C X Φ → PolynomialRingsNs1248 S) (ω : Fin ρ → O → C → PolynomialRingsNs1248 S),
      (∀ i j, matrixLinearDef_1192 S (d i j) = δ i (matrixLinearDef_1192 S (D.lin_indep_exists_lem φ j))) ∧ ∀ i o b, matrixLinearDef_1192 S (ω i o b) = D.towerBound (δ i) o b := by
  choose d hd using fun i j => hD.rep (hK i _ (deg_mem_of_nat_deg_lem h j))
  choose z hz using fun i (p : O × C) => hD.rep (hK i _ (matrix_linear_eventually_of_ideal_lem (.inl p)))
  exact ⟨d, fun i o b => ∑ c, D.A o b c * z i (o, c), hd, fun i o b => by
    simp only [map_sum, map_mul, hz]; rfl⟩

theorem ConvexMeasureSitesNs2.use (hD : D.ConvexMeasureSitesNs2) [Nonempty C] (h0 : CardStruct) (h_step_hyp_46592 : IsArtinGaloisMemPred42) {ρ : ℕ} (matrix_linear_mem_lem_1702 : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.PolynomialRingsNs448) {Φ τ : Type} [Fintype Φ] [Fintype τ] {φ : Φ → PolynomialRingsNs1248 S} (hφ : ∀ f, matrixLinearDef_1192 S (φ f) ∈ D.K)
    {d : Fin ρ → ArtinGaloisStruct252 O C X Φ → PolynomialRingsNs1248 S} {ω : Fin ρ → O → C → PolynomialRingsNs1248 S} (hd : ∀ i j, matrixLinearDef_1192 S (d i j) = δ i (matrixLinearDef_1192 S (D.lin_indep_exists_lem φ j)))
    (hω : ∀ i o b, matrixLinearDef_1192 S (ω i o b) = D.towerBound (δ i) o b) (t : τ → PolynomialRingsNs1248 S) (ht : ∀ x, matrixLinearDef_1192 S (t x) ∈ D.k₀) (a n : ℕ) (ha : 0 < a)
    (y y' : PolynomialRingsNs1248 S) (h : ∀ᶠ m in (S.𝒰 : Filter ℕ), y' m ≠ 0 ∧ ∀ (v : AbsoluteValue (S.k m) ℝ) (c : O → C) (E P : ℝ),
      (∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1) → ArtinGaloisLocNs v E → (∀ x, v (t x m) ≤ E) →
      (∀ (r : Fin ρ → Fin ρ → S.k m) (b : Fin ρ → ℝ), (∀ j, MatrixLinearNs2008 v (fun i o e => ω i o e m) (D.lin_indep_exists_lem φ · m) (fun i j => d i j m) c (r j) (b j)) →
        v (Matrix.of r).det ≤ P * ∏ j, b j) → v (y m) ≤ E ^ n * P ^ a ∧ v (y' m) ≤ E ^ n * P ^ a) :
    matrixLinearDef_1192 S y / matrixLinearDef_1192 S y' ∈ D.k₀ := by
  classical
  obtain ⟨n₀, h2⟩ := hD.prop_fld_1392
  have eK : IntermediateField.adjoin D.k₀ (Set.range fun j => matrixLinearDef_1192 S (D.lin_indep_exists_lem φ j)) = D.K :=
    le_antisymm (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact deg_mem_of_nat_deg_lem hφ j))
      (IntermediateField.adjoin.mono _ _ _ (by
        rintro _ ⟨⟨o, c⟩ | χ, rfl⟩
        · exact ⟨.inl (o, D.c₀ o, c), congrArg (matrixLinearDef_1192 S) ((congrArg (D.x o c / ·) (hD.one o)).trans (div_one _))⟩
        · exact ⟨.inr (.inl (χ, D.c₀)), congrArg (matrixLinearDef_1192 S) (hD.artin_galois_exists_lem_934 χ)⟩))
  refine artin_galois_prop_lem_1776 h0 h_step_hyp_46592 D.k₀ hD.o a (n + (Fintype.card (Fin ρ → C) + n₀ * ρ) * a) ha (D.lin_indep_exists_lem φ) δ d
    (Sum.elim (fun _ => false) (Sum.elim (fun _ => true) fun _ => false)) D.schemes_curves_prop_lem_1272 D.w (fun j => hD.matrix_linear_mem_of_mvpoly_poly_lem_134 _ (deg_mem_of_nat_deg_lem hφ j))
    (by rw [eK, matrix_linear_mem_lem_1702]) (fun i j => (hd i j).symm) hD.wt.1 hD.wt.2 (Sum.elim t (core_arithmetic_eq_lem_13294 2⁻¹ D.u D.u D.u)) (by
      rintro (x | x)
      · exact ht x
      · exact artin_galois_prop_lem_2140 (fun z => matrixLinearDef_1192 S z ∈ D.k₀) (by rw [artin_galois_eq_lem_9798, map_ofNat]; exact inv_mem (ofNat_mem _ 2))
          (fun c => ⟨hD.IsAbelianHeightsLePred24.2 c, inv_mem (hD.IsAbelianHeightsLePred24.2 c)⟩) hD.IsAbelianHeightsLePred24.2 hD.IsAbelianHeightsLePred24.2 x) y y' ?_
  have h1 := eventually_all.2 fun i => eventually_all.2 fun o =>
    hD.prop_fld_1170 (δ i) o (ω i o) (fun c c' => d i (.inl (o, c, c'))) (hω i o) fun c c' => hd i _
  filter_upwards [h, h1] with m h h1
  clear eK hd hω ht matrix_linear_mem_lem_1702
  refine ⟨h.1, fun v => ?_⟩
  choose c hc using fun o => Finite.exists_max fun c => v (D.x o c m)
  have hb : ∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1 := fun o => by
    have a1 : v 1 ≤ v (D.x o (c o) m) := (congrArg v (congrFun (hD.one o) m)).ge.trans (hc o _)
    rw [map_one] at a1
    exact ⟨v.pos_iff.1 (by linarith), fun c' => by rw [map_div₀]; exact div_le_one_of_le₀ (hc o c') (v.nonneg _)⟩
  refine ⟨{j | Sum.elim (fun p => p.2.1 = c p.1) (Sum.elim (fun p => p.2 = c) fun _ => True) j}, ?_,
    fun E R hE ht hR hM => ?_⟩
  · rintro (p | ⟨χ, c'⟩ | f) hj e
    · exact absurd e Bool.false_ne_true
    · obtain rfl : c' = c := hj
      refine ⟨?_, fun V => hD.tor m v _ χ V hb⟩
      change D.l χ m * (∏ o, D.x o (c' o) ^ D.e χ o) m ≠ 0
      rw [Finset.prod_apply]
      exact mul_ne_zero (hD.artin_galois_eq_lem_7742 χ m) (Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (hb o).1)
    · exact absurd e Bool.false_ne_true
  have PolynomialRingsNs1206 : 1 ≤ E ^ n₀ := one_le_pow₀ hE.1
  have := h.2 v c E (E ^ (Fintype.card (Fin ρ → C) + n₀ * ρ) * R) hb hE (fun x => ht (.inl x)) fun r b hr => by
    have mvpoly_poly_eq_lem_1986 : ∀ j, b j ≤ E ^ n₀ * b j := fun j => le_mul_of_one_le_left (zero_le_one.trans (hr j).1) PolynomialRingsNs1206
    have matrix_linear_eq_lem_4104 : ∀ j, 0 ≤ E ^ n₀ * b j := fun j => (zero_le_one.trans (hr j).1).trans (mvpoly_poly_eq_lem_1986 j)
    refine (matrix_det_card_le_lem_2 (C := C) hE hR (fun j => (matrix_linear_lt_lem_62 _ _ _ _).le) hM matrix_linear_eq_lem_4104 fun j => ?_).trans (le_of_eq ?_)
    · obtain ⟨a1, ⟨o, e, a2⟩ | ⟨χ, a2⟩ | ⟨f, a2, a3⟩⟩ := hr j
      · obtain ⟨A, a3, polynomial_rings_le_lem_1128⟩ := h2 m v E o (c o) hE (ht (.inr none))
          (fun e => ⟨ht (.inr (some (0, e))), ht (.inr (some (1, e)))⟩) (hb o).1 (hb o).2
        refine ⟨A e, fun c' => .inl (o, c o, c'), a2.trans (funext fun i => (polynomial_rings_le_lem_1128 _ _ (h1 i o) e).trans ?_),
          fun c' => ⟨rfl, mul_le_mul (a3 e c') (le_trans ?_ a1) (matrix_linear_lt_lem_62 _ _ _ _).le (zero_le_one.trans PolynomialRingsNs1206)⟩⟩
        · rw [Finset.sum_apply]
          exact Finset.sum_congr rfl fun c' _ => congrArg (A e c' * ·) ((congrArg (· * _) inv_one).trans (one_mul _)).symm
        · exact le_of_eq ((congrArg (· ^ 2) (max_eq_left ((hb o).2 c'))).trans (one_pow 2))
      · exact IsMultiplicativeSpectrumPoint.one' (matrix_linear_eq_lem_4104 j) ⟨Sum.inr (Sum.inl (χ, c)), rfl, a2, a1.trans (mvpoly_poly_eq_lem_1986 j)⟩
      · exact IsMultiplicativeSpectrumPoint.one' (matrix_linear_eq_lem_4104 j) ⟨Sum.inr (Sum.inr f), trivial,
          a2.trans (funext fun i => ((congrArg (· * _) inv_one).trans (one_mul _)).symm), a3.trans (mvpoly_poly_eq_lem_1986 j)⟩
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      ring
  rwa [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add] at this
end ArtinGaloisNs2300

end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
