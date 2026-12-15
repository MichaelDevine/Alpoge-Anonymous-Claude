import Proofs.PolynomialRings.PolynomialRingsNs96WittSubspaceNs1102
import Proofs.PolynomialRings.PolynomialRingsNs918PolynomialRingsEq
set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080.PolynomialRingsNs532
open MvPolynomial DynamicalSetting PolynomialRingsNs2250.A PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs96
def MatrixLinearNs1980 (Γ : CoreArithmeticNs2664) {ι κ : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, InjTypeclass (κ a)] (π : ∀ a, κ a → CoreArithmeticNs226 (ι a)) : Prop := CoreArithmeticNs1462 (Γ.primeDef_258 κ) fun z => π z.1 z.2
section
variable (K : ArtinGaloisNs206) {Γ Δ : CoreArithmeticNs2664} {ι κ : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, InjTypeclass (κ a)] {F : Γ.α → ℂ} {n r : Γ.α → ℕ}
  {x : ∀ a, ι a → ℂ} {A : ∀ a, CoreArithmeticNs226 (ι a)} {π : ∀ a, κ a → CoreArithmeticNs226 (ι a)} {S U : ∀ a, Set (ι a → ℂ)}
include K

theorem polynomial_rings_eq_lem_2522 {σ : Δ.α → Γ.α} (m : ArtinGaloisNs82 Γ Δ σ) (h : MatrixLinearNs1980 Γ π) : MatrixLinearNs1980 Δ fun b => π (σ b) :=
  have h : CoreArithmeticNs1462 (Γ.primeDef_258 κ) fun z => π z.1 z.2 := h
  (PolynomialRingsNs918.polynomial_rings_eq_lem_3520 K (((K.mor Γ κ).2.2.2.2.2 _ _ (PolynomialRingsNs918.polynomial_rings_eq_of_matrix_lem_166 K m (PolynomialRingsNs918.polynomial_rings_eq_lem_68 K Δ fun b => κ (σ b)))).2.1 _ (PolynomialRingsNs918.polynomial_rings_eq_lem_96 K Δ fun b => κ (σ b))) h :)
theorem submoduleDef_8 (Γ : CoreArithmeticNs2664) : WittSubspaceNs282 (Γ.polynomialRingsDef_562 fun _ => Unit) fun z => z.2 () := (PolynomialRingsNs918.core_arithmetic_eq_lem_4396 K (PolynomialRingsNs918.artin_galois_eq_zero_lem K Γ fun _ => Unit) (PolynomialRingsNs918.supp_coeff_eq_lem_16 _ ()) :)
theorem polynomial_rings_eq_lem_2086 {Φ : Γ.α → ℂ → Prop} (h : PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 fun _ => Unit) fun z => Φ z.1 (z.2 ())) : PolynomialRingsNs1076 Γ fun a => ∀ c, Φ a c :=
  PolynomialRingsNs918.polynomial_rings_eq_lem_78 (PolynomialRingsNs918.polynomial_rings_exists_lem_538 K (PolynomialRingsNs918.polynomial_rings_eq_lem_2682 K Γ) h) fun _ => ⟨fun o _ => o _, fun o c => o fun _ => c⟩
theorem polynomial_rings_eq_lem_642 (h : WittSubspaceNs282 Γ F) (h' : IsPolynomialRingsEqPred490 Γ x) : IsPolynomialRingsEqPred490 Γ fun a => F a • x a := (PolynomialRingsNs918.core_arithmetic_le_lem_90 K (PolynomialRingsNs918.mvpolyPolyIdealDef_116 K (PolynomialRingsNs918.polynomial_rings_eq_lem_68 K Γ ι) h) h' :)
theorem polynomial_rings_eq_lem_1228 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : IsPolynomialRingsEqPred490 Γ p) : IsPolynomialRingsEqPred490 Γ fun a => p a ∘ .inl :=
  (PolynomialRingsNs918.polynomial_rings_eq_lem_1446 K (PolynomialRingsNs918.polynomial_rings_eq_lem_68 K Γ ι) h ((K.core_arithmetic_eq_lem_18274 (Γ.primeDef_258 ι) (fun z => ι z.1) (fun z => κ z.1) fun _ => 0).2.2.2.2.2.2.1 _ (PolynomialRingsNs918.polynomial_rings_eq_lem_96 K Γ ι)).2.1 :)
theorem combinatoricsGraphDef_34 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : IsPolynomialRingsEqPred490 Γ p) : IsPolynomialRingsEqPred490 Γ fun a => p a ∘ .inr :=
  (PolynomialRingsNs918.polynomial_rings_eq_lem_1446 K (PolynomialRingsNs918.polynomial_rings_eq_lem_68 K Γ κ) h ((K.core_arithmetic_eq_lem_18274 (Γ.primeDef_258 κ) (fun z => κ z.1) (fun z => ι z.1) fun _ => 0).2.2.2.2.2.2.1 _ (PolynomialRingsNs918.polynomial_rings_eq_lem_96 K Γ κ)).2.2.1 :)
theorem polynomial_rings_eq_lem_4506 (h : SchemesCurvesNs588 Γ ι) (h' : SchemesCurvesNs588 Γ κ) : SchemesCurvesNs588 Γ fun a => ι a ⊕ κ a := (((K.core_arithmetic_eq_lem_18274 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2

variable [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι)
include t
theorem derivCoeffSumDef {y : ∀ a, κ a → ℂ} (h : IsPolynomialRingsEqPred490 Γ x) (h' : IsPolynomialRingsEqPred490 Γ y) : IsPolynomialRingsEqPred490 Γ fun a => Sum.elim (x a) (y a) := (K.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t x h).2.2.2.1 κ y h'
theorem polynomial_rings_ne_zero_lem_248 (h : IsPolynomialRingsEqPred490 Γ x) : PolynomialRingsNs1076 Γ fun a => x a ≠ 0 := PolynomialRingsNs918.matrix_linear_not_lem K (PolynomialRingsNs918.val_iff_lem_150 K t h (y := fun _ => 0) (PolynomialRingsNs918.absDef_12 K _))
theorem polynomial_rings_eq_lem_2052 (h : MatrixLinearNs1980 Γ π) (h' : IsPolynomialRingsEqPred490 Γ x) : IsPolynomialRingsEqPred490 Γ fun a => ev (π a) (x a) :=
  have h : CoreArithmeticNs1462 (Γ.primeDef_258 κ) fun z => π z.1 z.2 := h
  (PolynomialRingsNs918.poly_eq_of_mvpoly_lem_20 K (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K (PolynomialRingsNs918.polynomial_rings_eq_lem_68 K Γ κ) t) h (PolynomialRingsNs918.polynomial_rings_eq_lem_934 K (PolynomialRingsNs918.polynomial_rings_eq_lem_68 K Γ κ) h') :)
theorem wittWittMvpolyDef_10 (h : MatrixLinearNs1980 Γ π) : IsPolynomialRingsEqPred490 (Γ.polynomialRingsDef_562 ι) fun z => ev (π z.1) z.2 :=
  polynomial_rings_eq_lem_2052 K (π := fun z : (Γ.polynomialRingsDef_562 ι).α => π z.1) (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K (PolynomialRingsNs918.IsMvpolyPolyLtPred22 K Γ ι) t) (polynomial_rings_eq_lem_2522 K (PolynomialRingsNs918.IsMvpolyPolyLtPred22 K Γ ι) h) (PolynomialRingsNs918.artin_galois_eq_zero_lem K Γ ι)
theorem mvpoly_poly_ne_zero_lem_174 (h : CoreArithmeticNs1462 Γ A) : PolynomialRingsNs1076 Γ fun a => A a ≠ 0 :=
  PolynomialRingsNs918.matrix_linear_not_lem K (PolynomialRingsNs918.polynomial_rings_eq_lem_78 (PolynomialRingsNs918.polynomial_rings_exists_lem_538 K t (PolynomialRingsNs918.eq K h.2 (PolynomialRingsNs918.absDef_12 K _))) fun a => ⟨fun o y => by rw [o, map_zero], fun o => MvPolynomial.funext fun y => (o y).trans (map_zero _).symm⟩)
variable (E : IsPolynomialRingsExistsPred184)
include E
theorem tot_deg_le_lem_164 (hn : PolynomialRingsNs1072 Γ n) (Φ : ∀ a, CoreArithmeticNs226 (ι a) → Prop) (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ P : ∀ b, CoreArithmeticNs226 (ι (σ b)), CoreArithmeticNs1462 Δ P → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (P b)) :
    PolynomialRingsNs1076 Γ fun a => ∃ P : CoreArithmeticNs226 (ι a), P.totalDegree ≤ n a ∧ Φ a P :=
  PolynomialRingsNs918.polynomial_rings_eq_lem_78 ((E K Γ ι t n hn).2.1 (fun _ => Unit) (fun a P => Φ a (P ())) (PolynomialRingsNs918.polynomial_rings_eq_lem_2682 K Γ) fun Δ σ m P hP => h Δ σ m _
    (PolynomialRingsNs918.polynomial_rings_eq_lem_3520 K (((K.mor Δ fun _ => Unit).2.2.2.2.2 Δ id (K.mor Δ fun _ => Unit).1).2.1 (fun _ => ()) (PolynomialRingsNs918.supp_coeff_eq_lem_16 Δ ())) hP :))
    fun _ => ⟨fun ⟨P, a, b⟩ => ⟨fun _ => P, fun _ => a, b⟩, fun ⟨P, a, b⟩ => ⟨P (), a (), b⟩⟩

theorem polynomialRingsDef_1062 (hn : PolynomialRingsNs1072 Γ n) (hr : PolynomialRingsNs1072 Γ r) (hS : AbelianHeightsNs16 Γ S) : PolynomialRingsNs1076 Γ fun a => IsTotDegExistsPred16 (n a) (r a) (S a) := by
  refine PolynomialRingsNs918.polynomial_rings_eq_lem_78 (PolynomialRingsNs918.matrix_linear_not_lem K ((E K Γ ι t _ (PolynomialRingsNs918.supp_coeff_eq_lem_16 Γ 1)).2.1 (fun a => Fin (r a)) (fun a π => ¬ ∃ A : CoreArithmeticNs226 (Fin (r a)), A.totalDegree ≤ n a ∧ A ≠ 0 ∧ ∀ x ∈ S a, eval (ev π x) A = 0)
    (PolynomialRingsNs918.artinGaloisDef_1050 K hr :) fun Δ σ m π hπ => PolynomialRingsNs918.matrix_linear_not_lem K (tot_deg_le_lem_164 K (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m (PolynomialRingsNs918.artinGaloisDef_1050 K hr :) :) E (PolynomialRingsNs918.coeffDef_22 K m hn :) (fun b A => A ≠ 0 ∧ ∀ x ∈ S (σ b), eval (ev (π b) x) A = 0) fun Θ τ m' A hA => ?_)))
    fun a => ⟨fun h ⟨π, a, b⟩ => b ((h π a).imp fun _ o => ⟨o.2.1, o.1, o.2.2⟩), fun h π a => by_contra fun b => h ⟨π, a, fun ⟨A, o⟩ => b ⟨A, o.2.1, o.1, o.2.2⟩⟩⟩
  replace hπ : MatrixLinearNs1980 Δ π := hπ
  have artinGaloisDef_74 := PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m' (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m (PolynomialRingsNs918.artinGaloisDef_1050 K hr :) :)
  have h_tendsto_hyp_154 := PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m' (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m t :)
  have w := PolynomialRingsNs918.IsMvpolyPolyLtPred22 K Θ fun c => ι (σ (τ c))
  exact (PolynomialRingsNs918.matrix_linear_eq_lem_6810 K (mvpoly_poly_ne_zero_lem_174 K artinGaloisDef_74 hA) (PolynomialRingsNs918.polynomial_rings_exists_lem_538 K h_tendsto_hyp_154 (PolynomialRingsNs918.IsSubmoduleAbsExistsPred2 K (PolynomialRingsNs918.pS K m' (PolynomialRingsNs918.pS K m hS :) :) (PolynomialRingsNs918.eq K (PolynomialRingsNs918.poly_eq_of_mvpoly_lem_20 K (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K w artinGaloisDef_74 :) (PolynomialRingsNs918.polynomial_rings_eq_lem_3520 K w hA :) (wittWittMvpolyDef_10 K h_tendsto_hyp_154 (polynomial_rings_eq_lem_2522 K m' hπ :) :) :) (PolynomialRingsNs918.absDef_12 K _)))) :)

theorem tot_deg_exists_lem_6 (hn : PolynomialRingsNs1072 Γ n) (hr : PolynomialRingsNs1072 Γ r) (hS : AbelianHeightsNs16 Γ S) : PolynomialRingsNs1076 Γ fun a => IsTotDegExistsPred6 (n a) (r a) (S a) := by
  refine PolynomialRingsNs918.polynomial_rings_eq_lem_78 ((E K Γ ι t _ (PolynomialRingsNs918.supp_coeff_eq_lem_16 Γ 1)).2.1 (fun a => Fin (r a)) (fun a π => ∃ A : CoreArithmeticNs226 (Fin (r a)), A.totalDegree ≤ n a ∧ A ≠ 0 ∧ ∀ u, eval u A ≠ 0 → ∃ x ∈ S a, ev π x = u)
    (PolynomialRingsNs918.artinGaloisDef_1050 K hr :) fun Δ σ m π hπ => tot_deg_le_lem_164 K (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m (PolynomialRingsNs918.artinGaloisDef_1050 K hr :) :) E (PolynomialRingsNs918.coeffDef_22 K m hn :) (fun b A => A ≠ 0 ∧ ∀ u, eval u A ≠ 0 → ∃ x ∈ S (σ b), ev (π b) x = u) fun Θ τ m' A hA => ?_)
    fun a => ⟨fun ⟨π, B, a, b, c, d⟩ => ⟨π, a, B, c, b, d⟩, fun ⟨π, a, B, c, b, d⟩ => ⟨π, B, a, b, c, d⟩⟩
  replace hπ : MatrixLinearNs1980 Δ π := hπ
  have artinGaloisDef_74 := PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m' (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m (PolynomialRingsNs918.artinGaloisDef_1050 K hr :) :)
  have w := PolynomialRingsNs918.IsMvpolyPolyLtPred22 K Θ fun c => Fin (r (σ (τ c)))
  have h_tendsto_hyp_154 := PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K w (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m' (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m t :) :)
  have w' := PolynomialRingsNs918.IsMvpolyPolyLtPred22 K (Θ.polynomialRingsDef_562 fun c => Fin (r (σ (τ c)))) fun c => ι (σ (τ c.1))
  exact (PolynomialRingsNs918.matrix_linear_eq_lem_6810 K (mvpoly_poly_ne_zero_lem_174 K artinGaloisDef_74 hA) (PolynomialRingsNs918.polynomial_rings_exists_lem_538 K artinGaloisDef_74 (PolynomialRingsNs918.IsSubmoduleAbsExistsPred2 K (PolynomialRingsNs918.matrix_linear_not_lem K (PolynomialRingsNs918.eq K hA.2 (PolynomialRingsNs918.absDef_12 K _))) (PolynomialRingsNs918.norm_exists_lem_136 K h_tendsto_hyp_154 (PolynomialRingsNs918.matrix_linear_eq_lem_6810 K (PolynomialRingsNs918.pS K w (PolynomialRingsNs918.pS K m' (PolynomialRingsNs918.pS K m hS :) :) :)
    (PolynomialRingsNs918.val_iff_lem_150 K (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K w' (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K w artinGaloisDef_74 :) :) (wittWittMvpolyDef_10 K h_tendsto_hyp_154 (polynomial_rings_eq_lem_2522 K w (polynomial_rings_eq_lem_2522 K m' hπ :) :) :) (PolynomialRingsNs918.polynomial_rings_eq_lem_934 K w' (PolynomialRingsNs918.artin_galois_eq_zero_lem K Θ fun c => Fin (r (σ (τ c)))) :) :))))) :)

theorem complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (hn : PolynomialRingsNs1072 Γ n) (hS : AbelianHeightsNs16 Γ S) : PolynomialRingsNs1076 Γ fun a => IsMvpolyPolyEqZeroPred22 (n a) (S a) := by
  refine (E K Γ ι t n hn).1 _ fun Δ σ m r hr => (E K Δ _ (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m t :) _ (PolynomialRingsNs918.coeffDef_22 K m hn :)).1 (fun b a => IsTotDegExistsPred6 (n (σ b)) (r b) (S (σ b)) ∧ IsTotDegExistsPred16 a (r b + 1) (S (σ b)) ∧
    ∀ A : CoreArithmeticNs226 (ι (σ b)), A.totalDegree ≤ a → (∀ x ∈ S (σ b), eval x A = 0) ∨ IsTotDegExistsPred16 (n (σ b)) (r b) {x ∈ S (σ b) | eval x A = 0}) fun Θ τ m' a ha => ?_
  have h_tendsto_hyp_154 := PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m' (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m t :)
  have h1 := PolynomialRingsNs918.coeffDef_22 K m' (PolynomialRingsNs918.coeffDef_22 K m hn :)
  have h2 := PolynomialRingsNs918.coeffDef_22 K m' hr
  have h3 := PolynomialRingsNs918.pS K m' (PolynomialRingsNs918.pS K m hS :)
  refine PolynomialRingsNs918.matrix_linear_eq_lem_6810 K (tot_deg_exists_lem_6 K h_tendsto_hyp_154 E h1 h2 h3) (PolynomialRingsNs918.matrix_linear_eq_lem_6810 K (polynomialRingsDef_1062 K h_tendsto_hyp_154 E ha (PolynomialRingsNs918.polynomial_rings_eq_lem_2428 K h2 (PolynomialRingsNs918.supp_coeff_eq_lem_16 Θ 1) :) h3) (PolynomialRingsNs918.polynomial_rings_eq_lem_78 (PolynomialRingsNs918.matrix_linear_not_lem K (tot_deg_le_lem_164 K h_tendsto_hyp_154 E ha
    (fun c A => ¬ ((∀ x ∈ S (σ (τ c)), eval x A = 0) ∨ IsTotDegExistsPred16 (n (σ (τ c))) (r (τ c)) {x ∈ S (σ (τ c)) | eval x A = 0})) fun Ξ ρ m'' A hA => ?_))
    fun _ => ⟨fun h ⟨A, a, b⟩ => b (h A a), fun h A a => by_contra fun b => h ⟨A, a, b⟩⟩))
  have z := PolynomialRingsNs918.eq K hA.2 (PolynomialRingsNs918.absDef_12 K _)
  exact (PolynomialRingsNs918.matrix_linear_not_lem K (PolynomialRingsNs918.polynomial_rings_iff_lem_110 K (PolynomialRingsNs918.polynomial_rings_exists_lem_538 K (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m'' h_tendsto_hyp_154 :) (PolynomialRingsNs918.IsSubmoduleAbsExistsPred2 K (PolynomialRingsNs918.pS K m'' h3 :) z)) (polynomialRingsDef_1062 K (S := fun c => {x ∈ S (σ (τ (ρ c))) | eval x (A c) = 0}) (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m'' h_tendsto_hyp_154 :) E (PolynomialRingsNs918.coeffDef_22 K m'' h1 :) (PolynomialRingsNs918.coeffDef_22 K m'' h2 :)
    (PolynomialRingsNs918.matrix_linear_eq_lem_6810 K (PolynomialRingsNs918.pS K m'' h3 :) z :))) :)

theorem core_arithmetic_le_lem (hn : PolynomialRingsNs1072 Γ n) (hU : AbelianHeightsNs16 Γ U) (hS : AbelianHeightsNs16 Γ S) : PolynomialRingsNs1076 Γ fun a => LinearRecurrenceNs138 (n a) (U a) (S a) := by
  refine (E K Γ ι t n hn).2.1 (fun a => Fin (n a)) (fun a A => S a = {x ∈ U a | ∀ i, eval x (A i) = 0}) (PolynomialRingsNs918.artinGaloisDef_1050 K hn :) fun Δ σ m A hA => ?_
  replace hA : MatrixLinearNs1980 Δ A := hA
  have h_tendsto_hyp_154 := PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m t
  exact PolynomialRingsNs918.polynomial_rings_eq_lem_78 (PolynomialRingsNs918.polynomial_rings_exists_lem_538 K h_tendsto_hyp_154 (PolynomialRingsNs918.polynomial_rings_iff_lem_78 K (PolynomialRingsNs918.pS K m hS :) (PolynomialRingsNs918.matrix_linear_eq_lem_6810 K (PolynomialRingsNs918.pS K m hU :) (PolynomialRingsNs918.polynomial_rings_eq_lem_2910 K (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K (PolynomialRingsNs918.IsMvpolyPolyLtPred22 K Δ fun b => ι (σ b)) (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K m (PolynomialRingsNs918.artinGaloisDef_1050 K hn :) :) :) (PolynomialRingsNs918.eq K (wittWittMvpolyDef_10 K h_tendsto_hyp_154 hA :) (PolynomialRingsNs918.absDef_12 K _))))) :)
    fun _ => Set.ext_iff
end

theorem polynomial_rings_eq_lem_2460 (E : IsPolynomialRingsExistsPred184) : IsPolynomialRingsEqPred44 := by
  refine fun K => ⟨fun Γ ι _ _ t n U Z hn hU IsConvexMeasureExistsPred82 => ⟨core_arithmetic_le_lem K t E hn hU IsConvexMeasureExistsPred82, complex_analytic_eq_zero_of_mvpoly_poly_lem_12 K t E hn IsConvexMeasureExistsPred82⟩, fun Γ n N M hn hN hM => ?_⟩
  have core_arithmetic_eq_lem_25240 := PolynomialRingsNs918.artinGaloisDef_1050 K (PolynomialRingsNs918.polynomial_rings_eq_lem_2428 K hN (PolynomialRingsNs918.supp_coeff_eq_lem_16 Γ 1) :)
  have core_arithmetic_eq_lem_10966 := PolynomialRingsNs918.artinGaloisDef_1050 K (PolynomialRingsNs918.polynomial_rings_eq_lem_2428 K hM (PolynomialRingsNs918.supp_coeff_eq_lem_16 Γ 1) :)
  have coeffSumDef_6 := polynomial_rings_eq_lem_4506 K core_arithmetic_eq_lem_25240 core_arithmetic_eq_lem_10966
  have w := PolynomialRingsNs918.IsMvpolyPolyLtPred22 K Γ fun a => Fin (N a + 1) ⊕ Fin (M a + 1)
  have v := PolynomialRingsNs918.artin_galois_eq_zero_lem K Γ fun a => Fin (N a + 1) ⊕ Fin (M a + 1)
  have pr : AbelianHeightsNs16 Γ fun a => absDef_100 ℂ (N a) (M a) := (PolynomialRingsNs918.matrix_linear_eq_lem_6810 K (polynomial_rings_ne_zero_lem_248 K (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K w core_arithmetic_eq_lem_25240 :) (polynomial_rings_eq_lem_1228 K v :)) (polynomial_rings_ne_zero_lem_248 K (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K w core_arithmetic_eq_lem_10966 :) (combinatoricsGraphDef_34 K v :)) :)
  refine ⟨fun Z IsConvexMeasureExistsPred82 => ?_, pr, fun Z IsConvexMeasureExistsPred82 => ?_⟩
  · have w := PolynomialRingsNs918.IsMvpolyPolyLtPred22 K Γ fun a => Fin (N a + 1)
    have v := PolynomialRingsNs918.artin_galois_eq_zero_lem K Γ fun a => Fin (N a + 1)
    have w' := PolynomialRingsNs918.IsMvpolyPolyLtPred22 K (Γ.polynomialRingsDef_562 fun a => Fin (N a + 1)) fun _ => Unit
    have u := submoduleDef_8 K (Γ.polynomialRingsDef_562 fun a => Fin (N a + 1))
    exact (PolynomialRingsNs918.matrix_linear_eq_lem_6810 K (core_arithmetic_le_lem K (U := fun a => ({x | x ≠ 0} : Set (Fin (N a + 1) → ℂ))) core_arithmetic_eq_lem_25240 E hn (polynomial_rings_ne_zero_lem_248 K (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K w core_arithmetic_eq_lem_25240 :) v :) IsConvexMeasureExistsPred82) (PolynomialRingsNs918.matrix_linear_eq_lem_6810 K (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 K core_arithmetic_eq_lem_25240 E hn IsConvexMeasureExistsPred82) (PolynomialRingsNs918.polynomial_rings_exists_lem_538 K core_arithmetic_eq_lem_25240 (PolynomialRingsNs918.IsSubmoduleAbsExistsPred2 K IsConvexMeasureExistsPred82
      (polynomial_rings_eq_lem_2086 K (Γ := Γ.polynomialRingsDef_562 fun a => Fin (N a + 1)) (Φ := fun z c => c ≠ 0 → c • z.2 ∈ Z z.1) (PolynomialRingsNs918.IsSubmoduleAbsExistsPred2 K (PolynomialRingsNs918.matrix_linear_not_lem K (PolynomialRingsNs918.eq K u (PolynomialRingsNs918.absDef_12 K _))) (PolynomialRingsNs918.convex_measure_mem_lem_12 K (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K w' (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K w core_arithmetic_eq_lem_25240 :) :) (PolynomialRingsNs918.pS K w' (PolynomialRingsNs918.pS K w IsConvexMeasureExistsPred82 :) :) (polynomial_rings_eq_lem_642 K u (PolynomialRingsNs918.polynomial_rings_eq_lem_934 K w' v :) :) :) :))))) :)
  · have w' := PolynomialRingsNs918.IsMvpolyPolyLtPred22 K (Γ.polynomialRingsDef_562 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)) fun _ => Unit
    have w'' := PolynomialRingsNs918.IsMvpolyPolyLtPred22 K ((Γ.polynomialRingsDef_562 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)).polynomialRingsDef_562 fun _ => Unit) fun _ => Unit
    have u := PolynomialRingsNs918.mvpolyPolyIdealDef_116 K w'' (submoduleDef_8 K _)
    have u' := submoduleDef_8 K ((Γ.polynomialRingsDef_562 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)).polynomialRingsDef_562 fun _ => Unit)
    have v' := PolynomialRingsNs918.polynomial_rings_eq_lem_934 K w'' (PolynomialRingsNs918.polynomial_rings_eq_lem_934 K w' v :)
    have k := PolynomialRingsNs918.IsSubmoduleAbsExistsPred2 K (PolynomialRingsNs918.matrix_linear_not_lem K (PolynomialRingsNs918.eq K u (PolynomialRingsNs918.absDef_12 K _))) (PolynomialRingsNs918.IsSubmoduleAbsExistsPred2 K (PolynomialRingsNs918.matrix_linear_not_lem K (PolynomialRingsNs918.eq K u' (PolynomialRingsNs918.absDef_12 K _))) (PolynomialRingsNs918.convex_measure_mem_lem_12 K (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K w'' (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K w' (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K w coeffSumDef_6 :) :) :) (PolynomialRingsNs918.pS K w'' (PolynomialRingsNs918.pS K w' (PolynomialRingsNs918.pS K w IsConvexMeasureExistsPred82 :) :) :)
      (derivCoeffSumDef K (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K w'' (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K w' (PolynomialRingsNs918.polynomial_rings_eq_lem_6492 K w core_arithmetic_eq_lem_25240 :) :) :) (polynomial_rings_eq_lem_642 K u (polynomial_rings_eq_lem_1228 K v' :) :) (polynomial_rings_eq_lem_642 K u' (combinatoricsGraphDef_34 K v' :) :) :) :))
    exact (PolynomialRingsNs918.matrix_linear_eq_lem_6810 K (core_arithmetic_le_lem K coeffSumDef_6 E hn pr IsConvexMeasureExistsPred82) (PolynomialRingsNs918.matrix_linear_eq_lem_6810 K (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 K coeffSumDef_6 E hn IsConvexMeasureExistsPred82) (PolynomialRingsNs918.polynomial_rings_exists_lem_538 K coeffSumDef_6 (PolynomialRingsNs918.IsSubmoduleAbsExistsPred2 K IsConvexMeasureExistsPred82
      (polynomial_rings_eq_lem_2086 K (Γ := Γ.polynomialRingsDef_562 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)) (Φ := fun z s => ∀ t : ℂ, s ≠ 0 → t ≠ 0 → Sum.elim (s • (z.2 ∘ .inl)) (t • (z.2 ∘ .inr)) ∈ Z z.1)
        (polynomial_rings_eq_lem_2086 K (Γ := (Γ.polynomialRingsDef_562 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)).polynomialRingsDef_562 fun _ => Unit) (Φ := fun z t => z.2 () ≠ 0 → t ≠ 0 → Sum.elim (z.2 () • (z.1.2 ∘ .inl)) (t • (z.1.2 ∘ .inr)) ∈ Z z.1.1) k))))) :)

end PolynomialRingsNs1080.PolynomialRingsNs532
