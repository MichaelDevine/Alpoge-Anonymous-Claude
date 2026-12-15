import Proofs.PolynomialRings.MatrixLinearNs1998InjTypeclass

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080.PolynomialRingsNs918
open PolynomialRingsNs1080.MatrixLinearNs1998 MvPolynomial
variable (K : ArtinGaloisNs206) {Γ Δ : CoreArithmeticNs2664} {ι κ : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, InjTypeclass (κ a)] {P Q : Γ.α → Prop} {F G : Γ.α → ℂ} {n n' : Γ.α → ℕ}
  {x y : ∀ a, ι a → ℂ} {v : ∀ a, ι a} {A B : ∀ a, MvPolynomial (ι a) ℂ}

theorem polynomial_rings_eq_lem_78 (h : PolynomialRingsNs1076 Γ P) (e : ∀ a, Q a ↔ P a) : PolynomialRingsNs1076 Γ Q := (funext fun a => propext (e a) : Q = P) ▸ h
theorem polynomial_rings_eq_lem_5966 (h : WittSubspaceNs282 Γ F) (e : ∀ a, G a = F a) : WittSubspaceNs282 Γ G := (funext e : G = F) ▸ h
theorem supp_coeff_eq_lem_16 (Γ : CoreArithmeticNs2664) {T : Type} [InjTypeclass T] (c : T) : PolynomialRingsNs280 Γ (ι := fun _ => T) fun _ => c := ⟨fun _ => InjTypeclass.cd c, Primrec.const _, fun _ => rfl⟩
include K
variable (Γ ι) in
theorem polynomial_rings_eq_lem_68 : ArtinGaloisNs82 Γ (Γ.primeDef_258 ι) Sigma.fst := (K.mor Γ ι).2.1
variable (Γ ι) in
theorem IsMvpolyPolyLtPred22 : ArtinGaloisNs82 Γ (Γ.polynomialRingsDef_562 ι) Sigma.fst := (K.mor Γ ι).2.2.1
variable (Γ ι) in
theorem polynomial_rings_eq_lem_96 : PolynomialRingsNs280 (Γ.primeDef_258 ι) fun z => z.2 := (K.mor Γ ι).2.2.2.1
variable (Γ ι) in
theorem artin_galois_eq_zero_lem : IsPolynomialRingsEqPred490 (Γ.polynomialRingsDef_562 ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
section
variable {σ : Δ.α → Γ.α} (m : ArtinGaloisNs82 Γ Δ σ)
include m
theorem polynomial_rings_eq_of_matrix_lem_166 {Θ : CoreArithmeticNs2664} {τ : Θ.α → Δ.α} (m' : ArtinGaloisNs82 Δ Θ τ) : ArtinGaloisNs82 Γ Θ (σ ∘ τ) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem polynomial_rings_eq_lem_4284 (h : PolynomialRingsNs1076 Γ P) : PolynomialRingsNs1076 Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem mvpolyPolyIdealDef_116 (h : WittSubspaceNs282 Γ F) : WittSubspaceNs282 Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem polynomial_rings_eq_lem_6492 (h : SchemesCurvesNs588 Γ ι) : SchemesCurvesNs588 Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem coeffDef_22 (h : PolynomialRingsNs280 Γ v) : PolynomialRingsNs280 Δ fun b => v (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 v h
theorem polynomial_rings_eq_lem_3520 (h : CoreArithmeticNs1462 Γ A) : CoreArithmeticNs1462 Δ fun b => A (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem polynomial_rings_eq_lem_1446 (h : IsPolynomialRingsEqPred490 Γ x) {v : ∀ b, ι (σ b)} (core_arithmetic_eq_lem_15176 : PolynomialRingsNs280 Δ v) : WittSubspaceNs282 Δ fun b => x (σ b) (v b) := (mvpolyPolyIdealDef_116 K (((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v core_arithmetic_eq_lem_15176) h :)
theorem polynomial_rings_eq_lem_934 (h : IsPolynomialRingsEqPred490 Γ x) : IsPolynomialRingsEqPred490 Δ fun b => x (σ b) := (polynomial_rings_eq_lem_1446 K (polynomial_rings_eq_of_matrix_lem_166 K m (polynomial_rings_eq_lem_68 K Δ fun b => ι (σ b))) h (polynomial_rings_eq_lem_96 K Δ fun b => ι (σ b)) :)
theorem pS {S : ∀ a, Set (ι a → ℂ)} (h : AbelianHeightsNs16 Γ S) : AbelianHeightsNs16 Δ fun b => S (σ b) := (polynomial_rings_eq_lem_4284 K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h :)
end
theorem core_arithmetic_eq_lem_4396 (h : IsPolynomialRingsEqPred490 Γ x) (core_arithmetic_eq_lem_15176 : PolynomialRingsNs280 Γ v) : WittSubspaceNs282 Γ fun a => x a (v a) := (polynomial_rings_eq_lem_1446 K (K.mor Γ ι).1 h core_arithmetic_eq_lem_15176 :)
theorem matrix_linear_not_lem (h : PolynomialRingsNs1076 Γ P) : PolynomialRingsNs1076 Γ fun a => ¬ P a := (K.core_arithmetic_eq_lem_18562.1 Γ P P h).1
theorem matrix_linear_eq_lem_6810 (h : PolynomialRingsNs1076 Γ P) (h' : PolynomialRingsNs1076 Γ Q) : PolynomialRingsNs1076 Γ fun a => P a ∧ Q a := (K.core_arithmetic_eq_lem_18562.1 Γ P Q h).2 h'
theorem IsSubmoduleAbsExistsPred2 (h : PolynomialRingsNs1076 Γ P) (h' : PolynomialRingsNs1076 Γ Q) : PolynomialRingsNs1076 Γ fun a => P a → Q a := polynomial_rings_eq_lem_78 (matrix_linear_not_lem K (matrix_linear_eq_lem_6810 K h (matrix_linear_not_lem K h'))) fun _ => by tauto
theorem polynomial_rings_iff_lem_110 (h : PolynomialRingsNs1076 Γ P) (h' : PolynomialRingsNs1076 Γ Q) : PolynomialRingsNs1076 Γ fun a => P a ∨ Q a := polynomial_rings_eq_lem_78 (IsSubmoduleAbsExistsPred2 K (matrix_linear_not_lem K h) h') fun _ => by tauto
theorem polynomial_rings_iff_lem_78 (h : PolynomialRingsNs1076 Γ P) (h' : PolynomialRingsNs1076 Γ Q) : PolynomialRingsNs1076 Γ fun a => P a ↔ Q a := polynomial_rings_eq_lem_78 (matrix_linear_eq_lem_6810 K (IsSubmoduleAbsExistsPred2 K h h') (IsSubmoduleAbsExistsPred2 K h' h)) fun _ => iff_def
theorem eq (h : WittSubspaceNs282 Γ F) (h' : WittSubspaceNs282 Γ G) : PolynomialRingsNs1076 Γ fun a => F a = G a := (K.core_arithmetic_eq_lem_20320.1 Γ F G h h').1
theorem ad (h : WittSubspaceNs282 Γ F) (h' : WittSubspaceNs282 Γ G) : WittSubspaceNs282 Γ fun a => F a + G a := (K.core_arithmetic_eq_lem_20320.1 Γ F G h h').2.1
theorem core_arithmetic_le_lem_90 (h : WittSubspaceNs282 Γ F) (h' : WittSubspaceNs282 Γ G) : WittSubspaceNs282 Γ fun a => F a * G a := (K.core_arithmetic_eq_lem_20320.1 Γ F G h h').2.2.1
theorem mvpoly_poly_ideal_mem_lem_34 (h : WittSubspaceNs282 Γ F) (h' : WittSubspaceNs282 Γ G) : WittSubspaceNs282 Γ fun a => F a - G a := (K.core_arithmetic_eq_lem_20320.1 Γ F G h h').2.2.2.1
theorem tensorPower (h : WittSubspaceNs282 Γ F) (h' : PolynomialRingsNs1072 Γ n) : WittSubspaceNs282 Γ fun a => F a ^ n a := (K.core_arithmetic_eq_lem_20320.1 Γ F F h h).2.2.2.2.1 n h'
theorem absDef_12 (Γ : CoreArithmeticNs2664) : WittSubspaceNs282 Γ fun _ => 0 := polynomial_rings_eq_lem_5966 (K.core_arithmetic_eq_lem_20320.2.1 Γ _ (supp_coeff_eq_lem_16 Γ (0 : ℤ))) fun _ => Int.cast_zero.symm
theorem lin_indep_iff_of_mvpoly_poly_lem (Γ : CoreArithmeticNs2664) : WittSubspaceNs282 Γ fun _ => 1 := polynomial_rings_eq_lem_5966 (K.core_arithmetic_eq_lem_20320.2.1 Γ _ (supp_coeff_eq_lem_16 Γ (1 : ℤ))) fun _ => Int.cast_one.symm
theorem polynomial_rings_eq_lem_2428 (h : PolynomialRingsNs1072 Γ n) (h' : PolynomialRingsNs1072 Γ n') : PolynomialRingsNs1072 Γ fun a => n a + n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_add
theorem polynomial_rings_eq_lem_4442 (h : PolynomialRingsNs1072 Γ n) (h' : PolynomialRingsNs1072 Γ n') : PolynomialRingsNs1072 Γ fun a => n a - n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_sub
theorem polynomial_rings_le_lem_1772 (h : PolynomialRingsNs1072 Γ n) (h' : PolynomialRingsNs1072 Γ n') : PolynomialRingsNs1072 Γ fun a => n a * n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_mul
theorem norm_le_lem_1184 (h : PolynomialRingsNs1072 Γ n) (h' : PolynomialRingsNs1072 Γ n') : PolynomialRingsNs1076 Γ fun a => n a ≤ n' a := K.core_arithmetic_eq_lem_18562.2.1 Γ _ ((K.num.1 Γ n n' h h').2.2.2 _ Primrec.nat_le)
theorem polynomial_rings_eq_lem_2682 (Γ : CoreArithmeticNs2664) : SchemesCurvesNs588 Γ fun _ => Unit := (K.core_arithmetic_eq_lem_18274 Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem artinGaloisDef_1050 (h : PolynomialRingsNs1072 Γ n) : SchemesCurvesNs588 Γ fun a => Fin (n a) := (K.core_arithmetic_eq_lem_18274 Γ (fun _ => Unit) (fun _ => Unit) n).2.1 h
theorem combinatorics_graph_eq_lem_50 (Γ : CoreArithmeticNs2664) : SchemesCurvesNs588 Γ fun _ => Fin 2 := artinGaloisDef_1050 K (supp_coeff_eq_lem_16 Γ 2)
theorem mvpolyPolyIdealDef_200 (h : SchemesCurvesNs588 Γ ι) (h' : SchemesCurvesNs588 Γ κ) : SchemesCurvesNs588 Γ fun a => ι a × κ a := (((K.core_arithmetic_eq_lem_18274 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').1
theorem coeffDef_30 {w : ∀ a, κ a} (h : PolynomialRingsNs280 Γ v) (h' : PolynomialRingsNs280 Γ w) : PolynomialRingsNs280 Γ fun a => (v a, w a) := ((K.core_arithmetic_eq_lem_18274 Γ ι κ fun _ => 0).2.2.2.2.1 _).2 ⟨h, h'⟩
theorem polynomial_rings_eq_lem_3844 {v : ∀ a, Fin (n a)} (h : PolynomialRingsNs280 Γ v) : PolynomialRingsNs1072 Γ fun a => (v a).1 := ((K.core_arithmetic_eq_lem_18274 Γ (fun _ => Unit) (fun _ => Unit) n).2.2.2.1 v).1 h
theorem IsConvexMeasureEqPred148 {w : ∀ a, ι a} (h : PolynomialRingsNs280 Γ v) (h' : PolynomialRingsNs280 Γ w) : PolynomialRingsNs1076 Γ fun a => v a = w a :=
  K.core_arithmetic_eq_lem_18562.2.1 Γ _ (((K.core_arithmetic_eq_lem_18274 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 v h).2.2.2.1 w h')
theorem IsCoreArithmeticEqPred2 (h : WittSubspaceNs282 Γ F) (h' : WittSubspaceNs282 Γ G) : IsPolynomialRingsEqPred490 Γ fun a => ![F a, G a] :=
  polynomial_rings_eq_lem_5966 ((K.core_arithmetic_eq_lem_20320.1 _ _ _ (mvpolyPolyIdealDef_116 K (polynomial_rings_eq_lem_68 K Γ fun _ => Fin 2) h) (mvpolyPolyIdealDef_116 K (polynomial_rings_eq_lem_68 K Γ fun _ => Fin 2) h')).2.2.2.2.2 (fun z => z.2 = 0)
    (IsConvexMeasureEqPred148 K (polynomial_rings_eq_lem_96 K Γ fun _ => Fin 2) (supp_coeff_eq_lem_16 _ 0))) (by rintro ⟨a, i⟩; fin_cases i <;> rfl)
theorem polynomial_rings_eq_lem_1164 (h : CoreArithmeticNs1462 Γ A) (h' : CoreArithmeticNs1462 Γ B) : CoreArithmeticNs1462 Γ fun a => A a * B a := by
  obtain ⟨⟨N, n, h⟩, t⟩ := h
  obtain ⟨⟨N', n', h'⟩, t'⟩ := h'
  exact ⟨⟨_, polynomial_rings_eq_lem_2428 K n n', fun a => (totalDegree_mul _ _).trans (add_le_add (h a) (h' a))⟩, polynomial_rings_eq_lem_5966 (core_arithmetic_le_lem_90 K t t') fun _ => map_mul _ _ _⟩
theorem polynomial_rings_eq_lem_7364 (h : CoreArithmeticNs1462 Γ A) (h' : CoreArithmeticNs1462 Γ B) : CoreArithmeticNs1462 Γ fun a => A a - B a := by
  obtain ⟨⟨N, n, h⟩, t⟩ := h
  obtain ⟨⟨N', n', h'⟩, t'⟩ := h'
  exact ⟨⟨_, polynomial_rings_eq_lem_2428 K n n', fun a => (totalDegree_sub _ _).trans (max_le ((h a).trans le_self_add) ((h' a).trans le_add_self))⟩,
    polynomial_rings_eq_lem_5966 (mvpoly_poly_ideal_mem_lem_34 K t t') fun _ => map_sub _ _ _⟩
variable [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι)
include t
theorem polynomial_rings_eq_lem_2910 {P : (Σ a, ι a) → Prop} (h : PolynomialRingsNs1076 (Γ.primeDef_258 ι) P) : PolynomialRingsNs1076 Γ fun a => ∀ i, P ⟨a, i⟩ := (K.core_arithmetic_eq_lem_18562.2.2 Γ ι t).1 (fun a i => P ⟨a, i⟩) h
theorem polynomial_rings_exists_lem_538 {P : (Σ a, ι a → ℂ) → Prop} (h : PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 ι) P) : PolynomialRingsNs1076 Γ fun a => ∀ i, P ⟨a, i⟩ := ((K.core_arithmetic_eq_lem_18562.2.2 Γ ι t).2 (fun a i => P ⟨a, i⟩) h).1
theorem PolynomialRingsStruct354 {P : (Σ a, ι a) → Prop} (h : PolynomialRingsNs1076 (Γ.primeDef_258 ι) P) : PolynomialRingsNs1076 Γ fun a => ∃ i, P ⟨a, i⟩ := polynomial_rings_eq_lem_78 (matrix_linear_not_lem K (polynomial_rings_eq_lem_2910 K t (matrix_linear_not_lem K h))) fun _ => not_forall_not.symm
theorem norm_exists_lem_136 {P : (Σ a, ι a → ℂ) → Prop} (h : PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 ι) P) : PolynomialRingsNs1076 Γ fun a => ∃ i, P ⟨a, i⟩ := polynomial_rings_eq_lem_78 (matrix_linear_not_lem K (polynomial_rings_exists_lem_538 K t (matrix_linear_not_lem K h))) fun _ => not_forall_not.symm
theorem convex_measure_mem_lem_12 {S : ∀ a, Set (ι a → ℂ)} (h : AbelianHeightsNs16 Γ S) (h' : IsPolynomialRingsEqPred490 Γ x) : PolynomialRingsNs1076 Γ fun a => x a ∈ S a := ((K.core_arithmetic_eq_lem_18562.2.2 Γ ι t).2 (fun a i => i ∈ S a) h).2 x h'
theorem val_iff_lem_150 (h : IsPolynomialRingsEqPred490 Γ x) (h' : IsPolynomialRingsEqPred490 Γ y) : PolynomialRingsNs1076 Γ fun a => x a = y a := polynomial_rings_eq_lem_78 (polynomial_rings_eq_lem_2910 K t (eq K h h')) fun _ => funext_iff
theorem matrix_linear_le_lem_2338 {F : (Σ a, ι a) → ℂ} (h : WittSubspaceNs282 (Γ.primeDef_258 ι) F) : WittSubspaceNs282 Γ fun a => ∑ i, F ⟨a, i⟩ := (K.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t (fun a i => F ⟨a, i⟩) h).1
theorem card_abs_prod_le_lem {F : (Σ a, ι a) → ℂ} (h : WittSubspaceNs282 (Γ.primeDef_258 ι) F) : WittSubspaceNs282 Γ fun a => ∏ i, F ⟨a, i⟩ := (K.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t (fun a i => F ⟨a, i⟩) h).2.1
theorem poly_eq_of_mvpoly_lem_20 (h : CoreArithmeticNs1462 Γ A) (h' : IsPolynomialRingsEqPred490 Γ x) : WittSubspaceNs282 Γ fun a => eval (x a) (A a) := (K.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t x h').2.2.2.2.1 (fun a y => eval y (A a)) h.2
theorem deriv_eq_lem_552 (h : CoreArithmeticNs1462 Γ A) (h' : PolynomialRingsNs280 Γ v) : CoreArithmeticNs1462 Γ fun a => pderiv (v a) (A a) := ((K.matrix_linear_eq_of_mvpoly_poly_lem_274 Γ ι t).2 A h).1 v h'
end PolynomialRingsNs1080.PolynomialRingsNs918
