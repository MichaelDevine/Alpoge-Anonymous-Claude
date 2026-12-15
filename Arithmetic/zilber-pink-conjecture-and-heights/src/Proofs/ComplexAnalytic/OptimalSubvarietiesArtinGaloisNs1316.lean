import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticEqPart4
import Proofs.MatrixLinear.MatrixLinearNs1840SumMem1990
import Proofs.ComplexAnalytic.MatrixLinearNs1842MvpolyPolyStruct310
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open CoreArithmeticNs1418 (E ContainsSpecialLinear)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure ArtinGaloisNs1316 (G R : ℕ) : Prop where
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ContainsSpecialLinear R
  lin : 2 * G + 1 ≤ R
  sq : (G + G) * (G + G) ≤ R
theorem ArtinGaloisNs1316.up {G R : ℕ} (h : ArtinGaloisNs1316 G R) (k : ℕ) : ArtinGaloisNs1316 G (E k R) := ⟨h.matrix_linear_mem_of_mvpoly_poly_lem_134.E k, CoreArithmeticNs1418.core_arithmetic_le_lem_5026 k h.lin, CoreArithmeticNs1418.core_arithmetic_le_lem_5026 k h.sq⟩
theorem ArtinGaloisNs1316.mono {G G' R : ℕ} (h : ArtinGaloisNs1316 G R) (e : G' ≤ G) : ArtinGaloisNs1316 G' R :=
  ⟨h.matrix_linear_mem_of_mvpoly_poly_lem_134, by have := h.lin; omega, le_trans (by gcongr) h.sq⟩
theorem ArtinGaloisNs1316.core_arithmetic_mem_lem_6 {g r R : ℕ} (h : ArtinGaloisNs1316 (g + r) R) : g ≤ R := by have := h.lin; omega
theorem ArtinGaloisNs1316.r {g r R : ℕ} (h : ArtinGaloisNs1316 (g + r) R) : r ≤ R := by have := h.lin; omega
theorem ArtinGaloisNs1316.s {G R : ℕ} (h : ArtinGaloisNs1316 G R) : G ≤ R := by have := h.lin; omega
theorem ArtinGaloisNs1316.c {G R a b : ℕ} (h : ArtinGaloisNs1316 G R) (ha : a ≤ G + G) (hb : b ≤ G + G) : a * b ≤ R := (Nat.mul_le_mul ha hb).trans h.sq
theorem matrixDef_724 {a b c R : ℕ} (h : c ≤ E a (E b R)) : c ≤ E (a + b) R := CoreArithmeticNs1418.abs_le_lem_1444 a b R ▸ h

def IsComplexAnalyticExistsPred52 : Prop := ∀ g R₀ : ℕ, ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ c : ℝ, c⁻¹ ≤ E 1 R₀ ∧ 0 < c ∧
  ∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ)
def SubmoduleCardAbsStruct4 : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def IsAbsExistsPred86 : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 25 R₀ ∧
  ∀ (𝔩 : Lie (g + r)) T N, IsSubmoduleMatrixAbsLePred c T → ArtinGaloisNs1668 𝔩 T → MatrixLinearNs466 𝔩 N →
  ∃ (q : ℕ) (v₀ : MatrixLinearNs2262 g r ℤ) (s₀ : MatrixLinearNs1734 r ℤ) (h_step_hyp_27536 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) h_step_hyp_27536 𝔩 ∧ IsConvexMeasureLtPred g r ∈ h_step_hyp_27536.normalizer ∧
    (ConvexMeasureNs1540 𝔩 T → IsConvexMeasureLtPred g r ∈ h_step_hyp_27536) ∧ MatrixLinearNs1724 (tensorLiouvilleDef_20 h_step_hyp_27536).toSubmodule ((N + 2) ^ e) ∧ MatrixLinearNs1724 (submoduleAbsDef_2 h_step_hyp_27536) ((N + 2) ^ e) ∧
    MatrixLinearNs1724 (core_arithmetic_eq_lem_192 h_step_hyp_27536) ((N + 2) ^ e)
namespace MatrixLinearNs1842
section
open MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4)
def IsMvpolyPolyExpExistsPred10 : Prop := ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (X : ℝ) (h : MvPolynomial (Option d) ℤ)
  (S : Set (WittSubspaceNs134 G (Option d) e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)) (f : complexAnalyticDef_90 G → complexAnalyticDef_90 G') (π : Γ →* IsMultiplicativeSpectrumPoint G'), 2 ≤ X → PolynomialRingsNs10 X h →
  MvPolynomial.X none ∣ h → AnalyticMvpolyPolyStruct (mvpolyPolyMvpolyDef_446 h) S Γ → IsConnected S → IsCardExistsPred20 X S Γ → MvpolyPolyStruct310 S Γ f π (Real.exp (X ^ c)) →
  ∃ s y n β convex_measure_exists_lem_240 T, ∃ (A : Set Γ) (b o : Option d → ℂ) (σ : ℂ → TensorLiouvilleUltraNs G e) (a : MatrixLinearNs2678 G') (k : ℕ),
    MvpolyPolyStruct392 (mvpolyPolyMvpolyDef_446 h) S Γ X s y n β convex_measure_exists_lem_240 T ∧ (∀ u ∈ MatrixLinearNs4, ‖convex_measure_eq_lem_4730 s y u‖ ≤ Real.exp (X ^ c)) ∧ X ≤ X ^ c ∧
    a.IsAnalyticLtPred ∧ a.c = 0 ∧ Real.exp (-X ^ c) ≤ a.R ∧ (∀ t, a.β t = f (σ t).1) ∧
    (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ Real.exp (X ^ c)) ∧
    (∀ m Q : ℕ, 0 < Q → m ≤ Q → IsExpAbsExistsPred (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)) ∧
    Submonoid.closure A = ⊤ ∧ (k : ℝ) ≤ X ^ c ∧ (∀ γ ∈ A, CoreArithmeticNs908 MatrixLinearNs42 k a (a.map (complexAnalyticDef_36 (π γ)))) ∧
    ∀ i (G'' : ℕ) (F : complexAnalyticDef_90 G' → complexAnalyticDef_90 G''), AnalyticOnNhd ℂ F (ArtinGaloisNs2080 G') → Set.MapsTo F (ArtinGaloisNs2080 G') (ArtinGaloisNs2080 G'') →
      Eqv (Real.exp (X ^ c)) (sym (F (a.β 0))) (sym (F (f (β i I).1)))
end
namespace MatrixLinearNs1840
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 MatrixLinearNs2678 CoreArithmeticNs908 MatrixLinearNs42 ConvexMeasureNs1988 ConvexMeasureNs104 Eqv complexAnalyticDef_72)
def IsAbsExistsPred18 : Prop := ∀ g r, ∀ R₀ : ℕ, ArtinGaloisNs1316 (g + r) R₀ → ∃ c : ℕ, c ≤ E 1 R₀ ∧
  ∀ (lam : ℝ), ∀ w ∈ ArtinGaloisNs2080 (g + r), sum_mem_lem_1990 lam w ∈ absDef_574 g r ∧
  (∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → sum_mem_lem_1990 lam (complexAnalyticDef_36 γ w) = arithmeticAction γ.1 (sum_mem_lem_1990 lam w)) ∧
  ∀ B : ℝ, 2 ≤ B → |lam| ≤ B → AbelianHeightsNs314 B (IsAbsExistsPred380 w) → AbelianHeightsNs314 (B ^ c) (sum_mem_lem_1990 lam w) ∧ CoreArithmeticNs626 (B ^ c) (sum_mem_lem_1990 lam w)
def IsComplexAnalyticExistsPred16 : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, ArtinGaloisNs1316 (g + r) R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 4 R₀ ∧
  ∀ T ∈ absDef_574 g r, ∀ (γ : IsMultiplicativeSpectrumPoint (g + r)) (B : ℝ), 2 ≤ B → CoreArithmeticNs626 B T → MatrixLinearNs1276 γ →
  IsSubmoduleMatrixAbsLePred c (arithmeticAction γ.1 T) → AbelianHeightsNs314 (B ^ e) γ.1 ∧ AbelianHeightsNs314 (B ^ e) γ⁻¹.1
def IsSubmoduleExistsPred58 : Prop := ∀ g r, ∀ R₀ : ℕ, ArtinGaloisNs1316 (g + r) R₀ → ∃ e : ℕ, e ≤ E 1 R₀ ∧
  (∀ N q v₀ s₀ 𝔥 B L (𝔮 : Lie (g + r)), MatrixLinearNs1280 N q v₀ s₀ 𝔥 B L 𝔮 →
    MatrixLinearNs1724 𝔮.toSubmodule ((N + 2) ^ e)) ∧ ∀ (N : ℕ) (γ : IsMultiplicativeSpectrumPoint (g + r)) (𝔮 val_fld_1926 : Lie (g + r)), AbelianHeightsNs314 N γ.1 → AbelianHeightsNs314 N γ⁻¹.1 →
    MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔮 val_fld_1926 → MatrixLinearNs1724 val_fld_1926.toSubmodule N → MatrixLinearNs1724 𝔮.toSubmodule ((N + 2) ^ e)
def IsNcardAbsExistsPred44 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → Fintype.card m * Fintype.card n ≤ R₀ → ∃ e : ℕ, e ≤ E 11 R₀ ∧
  ∀ N : ℕ,
  (∃ 𝒰 : Finset (Submodule ℚ (Matrix m n ℚ)), 𝒰.card ≤ (N + 2) ^ e ∧ ∀ U, MatrixLinearNs1724 U N → U ∈ 𝒰) ∧
  ∀ (U : Submodule ℚ (Matrix m n ℚ)) x, MatrixLinearNs1724 U N → x ∉ U → ∃ l : Matrix m n ℤ, AbelianHeightsNs314 ((N + 2) ^ e) l ∧ card_abs_prod_le_lem l x ≠ 0 ∧
    ∀ y ∈ U, card_abs_prod_le_lem l y = 0
def IsSubmoduleExistsPred48 : Prop := ∀ g r, ∀ R₀ : ℕ, ArtinGaloisNs1316 (g + r) R₀ → ∃ e : ℕ, e ≤ E 2 R₀ ∧
  ∀ (𝔥 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) τ (X : ℝ), 2 ≤ X → MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 τ →
  AbelianHeightsNs314 X (artinGaloisDef_132 τ) → (∀ A ∈ 𝔥, ∀ v ∈ B, A * v ∈ B) → ∃ P : Fin r → Fin r → AbelianHeightsNs14 g ℚ, (∀ x, MatrixLinearNs98 P x ∈ B) ∧ (∀ x ∈ B, MatrixLinearNs98 P x = x) ∧
    ∀ j k, AbelianHeightsNs314 (X ^ e) (P j k) ∧ ∀ A ∈ 𝔥, A * P j k = P j k * A
def IsSubmoduleAbsExistsPred74 : Prop := ∀ g r, ∀ R₀ : ℕ, ArtinGaloisNs1316 (g + r) R₀ → ∃ c : ℕ, c ≤ E 14 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* IsMultiplicativeSpectrumPoint (g + r)) (π : Γ →* IsMultiplicativeSpectrumPoint g) (𝒯 : Set (Bool → ArtinGaloisNs1088 g))
  (A : Set Γ) (B ε : ℝ) (N : ℕ) (𝔥 : Lie g) 𝔮 T₀, ConvexMeasureNs1988 (fun _ => π) 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → (N : ℝ) ≤ B →
  MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1658 π A B → MatrixLinearNs1724 𝔥.toSubmodule N → (∀ T, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T → MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 (tau_2 T)) → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T₀ → (fun _ => tau_2 T₀) ∈ 𝒯 →
  ArtinGaloisNs1758 B T₀ → (∀ γ, tau_2 (arithmeticAction (ρ γ).1 T₀) = arithmeticAction (π γ).1 (tau_2 T₀)) → (∀ γ, ConvexMeasureNs104 A c γ → PolynomialRingsNs2168 𝔮 B ε (arithmeticAction (ρ γ).1 T₀)) → 0 ≤ ε →
  ε * B ^ c ≤ 1 → ∀ τ ∈ 𝒯, MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 (τ false)
def IsSubmoduleAbsExistsPred14 : Prop := ∀ g r, ∀ R₀ : ℕ, ArtinGaloisNs1316 (g + r) R₀ → ∃ c : ℕ, c ≤ E 12 R₀ ∧
  ∀ (B ε : ℝ) (N q : ℕ) v₀ s₀ 𝔥 U L (𝔮 : Lie (g + r)) T₀ (γ : IsMultiplicativeSpectrumPoint (g + r)), 2 ≤ B → (N : ℝ) ≤ B →
  MatrixLinearNs1280 N q v₀ s₀ 𝔥 U L 𝔮 → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T₀ → MatrixLinearNs1276 γ → PolynomialRingsNs2168 𝔮 B ε (arithmeticAction γ.1 T₀) → MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 (tau_2 (arithmeticAction γ.1 T₀)) →
  (∀ x : AbelianHeightsNs14 g ℚ, (∀ A ∈ 𝔥, A * x = x * A) → combinatoricsGraphDef_32 (artin_galois_mem_lem_1100 γ.1) * x = x * combinatoricsGraphDef_32 (artin_galois_mem_lem_1100 γ.1)) → 0 ≤ ε → ε * B ^ c ≤ 1 →
    OptimalSubvarieties.ConvexMeasureNs1540 𝔮 (arithmeticAction γ.1 T₀)
def IsExpCardExistsPred4 : Prop := ∀ g r c₀, ∀ R₀ : ℕ, ArtinGaloisNs1316 (g + r) R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ E 29 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* IsMultiplicativeSpectrumPoint (g + r)) π 𝒯 A a (lam Y Z : ℝ) (δ : IsMultiplicativeSpectrumPoint (g + r)),
  MatrixLinearStruct178 c₀ ρ π 𝒯 A a lam Y → MatrixLinearNs1276 δ → AbelianHeightsNs314 (Real.exp Y) (IsAbsExistsPred380 (complexAnalyticDef_36 δ (a.β 0))) → Y ≤ Z → ∃ (𝔮 : Lie (g + r)) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧ sum_mem_lem_1990 lam (a.β t) ∈ 𝒯 ∧
      combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction δ.1 (sum_mem_lem_1990 lam (a.β t))) = 𝔮 ∧ ∃ (N N' : ℕ) (γ : IsMultiplicativeSpectrumPoint (g + r)), (N : ℝ) ≤ Z ^ c ∧ (N' : ℝ) ≤ Real.exp (Z ^ c) ∧
        MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (sum_mem_lem_1990 lam (a.β t))) N ∧ MatrixLinearNs1724 𝔮.toSubmodule N' ∧ MatrixLinearNs1276 γ ∧ AbelianHeightsNs314 N' γ.1 ∧ AbelianHeightsNs314 N' γ⁻¹.1 ∧
        ∃ q v₀ s₀ 𝔥 U L, MatrixLinearNs1280 N' q v₀ s₀ 𝔥 U L (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction γ.1 (arithmeticAction δ.1 (sum_mem_lem_1990 lam (a.β t)))))
def IsSubmoduleExpExistsPred : Prop := ∀ g r c₀, ∀ R₀ : ℕ, ArtinGaloisNs1316 (g + r) R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ E 30 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* IsMultiplicativeSpectrumPoint (g + r)) π 𝒯 A a (lam Y : ℝ) (δ : IsMultiplicativeSpectrumPoint (g + r)),
  MatrixLinearStruct178 c₀ ρ π 𝒯 A a lam Y → MatrixLinearNs1276 δ → AbelianHeightsNs314 (Real.exp Y) (IsAbsExistsPred380 (complexAnalyticDef_36 δ (a.β 0))) → ∃ T ∈ 𝒯, ∃ N N' : ℕ, (N : ℝ) ≤ Y ^ c ∧
    (N' : ℝ) ≤ Real.exp (Y ^ c) ∧ MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ T) N ∧ MatrixLinearNs1724 (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction δ.1 T)).toSubmodule N' ∧ ∀ P ∈ 𝒯, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ T) P
end MatrixLinearNs1840
end MatrixLinearNs1842
end OptimalSubvarieties
