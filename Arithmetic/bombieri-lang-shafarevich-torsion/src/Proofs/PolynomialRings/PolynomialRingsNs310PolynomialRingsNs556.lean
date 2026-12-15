import Proofs.PolynomialRings.MatrixLinearNs1998InjTypeclass
import Proofs.PolynomialRings.PolynomialRingsNs310MvpolyPoly182

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PolynomialRingsNs1080.PolynomialRingsNs310
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 Classical
structure PolynomialRingsNs556 : Prop where
  mor : IsPolynomialRingsEqPred1008
  core_arithmetic_eq_lem_18562 : IsPolynomialRingsEqPred162
  core_arithmetic_eq_lem_18274 : IsPolynomialRingsIffPred30
  num : CoreArithmeticNs938
  core_arithmetic_eq_lem_20320 : IsSumProdEqPred4
theorem polynomial_rings_eq_lem_4526 {Γ : CoreArithmeticNs2664} {P Q : Γ.α → Prop} (e : ∀ a, P a ↔ Q a) (h : PolynomialRingsNs1076 Γ Q) : PolynomialRingsNs1076 Γ P := let ⟨R, g, q⟩ := h; ⟨R, g, fun a => (e a).trans (q a)⟩
theorem combinatorics_graph_eq_lem_6196 {Γ : CoreArithmeticNs2664} {F G : Γ.α → ℂ} (e : ∀ a, F a = G a) (h : WittSubspaceNs282 Γ G) : WittSubspaceNs282 Γ F := (_root_.funext e : F = G) ▸ h
namespace PolynomialRingsNs556
variable (k : PolynomialRingsNs556) {Γ Δ : CoreArithmeticNs2664} {ι : Γ.α → Type} [∀ a, InjTypeclass (ι a)] {σ : Δ.α → Γ.α} {N : Γ.α → ℕ}
include k
theorem primeDef_258 (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)] : ArtinGaloisNs82 Γ (Γ.primeDef_258 ι) Sigma.fst := (k.mor Γ ι).2.1
theorem polynomialRingsDef_562 (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)] : ArtinGaloisNs82 Γ (Γ.polynomialRingsDef_562 ι) Sigma.fst := (k.mor Γ ι).2.2.1
theorem convex_measure_eq_zero_lem_18 (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)] : PolynomialRingsNs280 (Γ.primeDef_258 ι) fun z => z.2 := (k.mor Γ ι).2.2.2.1
theorem artin_galois_eq_zero_lem (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)] : IsPolynomialRingsEqPred490 (Γ.polynomialRingsDef_562 ι) fun z => z.2 := (k.mor Γ ι).2.2.2.2.1
theorem IsConvexMeasureExistsPred2 (h : ArtinGaloisNs82 Γ Δ σ) {F : Γ.α → ℂ} (f : WittSubspaceNs282 Γ F) : WittSubspaceNs282 Δ fun b => F (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.2.1 F f
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1356 (h : ArtinGaloisNs82 Γ Δ σ) (t : SchemesCurvesNs588 Γ ι) : SchemesCurvesNs588 Δ fun b => ι (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.1 t
theorem matrix_eq_lem_36 (h : ArtinGaloisNs82 Γ Δ σ) {v : ∀ a, ι a} (d : PolynomialRingsNs280 Γ v) : PolynomialRingsNs280 Δ fun b => v (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.1 v d
theorem pp (h : ArtinGaloisNs82 Γ Δ σ) {P : ∀ a, MvPolynomial (ι a) ℂ} (p : CoreArithmeticNs1462 Γ P) : CoreArithmeticNs1462 Δ fun b => P (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.2 P p
theorem core_arithmetic_eq_lem_4396 (h : ArtinGaloisNs82 Γ Δ σ) {x : ∀ a, ι a → ℂ} (hx : IsPolynomialRingsEqPred490 Γ x) {v : ∀ b, ι (σ b)} (d : PolynomialRingsNs280 Δ v) : WittSubspaceNs282 Δ fun b => x (σ b) (v b) :=
  k.IsConvexMeasureExistsPred2 (((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.1 v d) hx
theorem coreArithmeticDef_584 (h : ArtinGaloisNs82 Γ Δ σ) {x : ∀ a, ι a → ℂ} (hx : IsPolynomialRingsEqPred490 Γ x) : IsPolynomialRingsEqPred490 Δ fun b => x (σ b) :=
  k.core_arithmetic_eq_lem_4396 (Δ := Δ.primeDef_258 fun b => ι (σ b)) (σ := fun z => σ z.1) (((k.mor Γ ι).2.2.2.2.2 Δ σ h).1 _ _ (k.primeDef_258 _)) hx (k.convex_measure_eq_zero_lem_18 _)
theorem submoduleDef_8 (Γ : CoreArithmeticNs2664) : WittSubspaceNs282 (Γ.polynomialRingsDef_562 fun _ => Unit) fun z => z.2 () :=
  k.core_arithmetic_eq_lem_4396 (σ := id) (k.mor _ fun _ => Unit).1 (k.artin_galois_eq_zero_lem fun _ : Γ.α => Unit) (v := fun _ => ()) ⟨fun _ => 0, Primrec.const _, fun _ => rfl⟩
theorem submoduleDef_248 (Γ : CoreArithmeticNs2664) (z : ℤ) : WittSubspaceNs282 Γ fun _ => (z : ℂ) := k.core_arithmetic_eq_lem_20320.2.1 Γ (fun _ => z) ⟨fun _ => InjTypeclass.cd z, Primrec.const _, fun _ => rfl⟩
theorem coeff_eq_lem_2 (Γ : CoreArithmeticNs2664) : WittSubspaceNs282 Γ fun _ => 0 := combinatorics_graph_eq_lem_6196 (fun _ => Int.cast_zero.symm) (k.submoduleDef_248 Γ 0)
theorem coreArithmeticDef_42 (Γ : CoreArithmeticNs2664) : WittSubspaceNs282 Γ fun _ => 1 := combinatorics_graph_eq_lem_6196 (fun _ => Int.cast_one.symm) (k.submoduleDef_248 Γ 1)
theorem matrix_linear_not_lem {P : Γ.α → Prop} (p : PolynomialRingsNs1076 Γ P) : PolynomialRingsNs1076 Γ fun a => ¬ P a := (k.core_arithmetic_eq_lem_18562.1 Γ P P p).1
theorem matrix_linear_eq_lem_6810 {P Q : Γ.α → Prop} (p : PolynomialRingsNs1076 Γ P) (q : PolynomialRingsNs1076 Γ Q) : PolynomialRingsNs1076 Γ fun a => P a ∧ Q a := (k.core_arithmetic_eq_lem_18562.1 Γ P Q p).2 q
theorem eq {F G : Γ.α → ℂ} (f : WittSubspaceNs282 Γ F) (g : WittSubspaceNs282 Γ G) : PolynomialRingsNs1076 Γ fun a => F a = G a := (k.core_arithmetic_eq_lem_20320.1 Γ F G f g).1
theorem mul {F G : Γ.α → ℂ} (f : WittSubspaceNs282 Γ F) (g : WittSubspaceNs282 Γ G) : WittSubspaceNs282 Γ fun a => F a * G a := (k.core_arithmetic_eq_lem_20320.1 Γ F G f g).2.2.1
theorem computable_eq_lem_50 {F G : Γ.α → ℂ} {P : Γ.α → Prop} [DecidablePred P] (p : PolynomialRingsNs1076 Γ P) (f : WittSubspaceNs282 Γ F) (g : WittSubspaceNs282 Γ G) : WittSubspaceNs282 Γ fun a => if P a then F a else G a :=
  (k.core_arithmetic_eq_lem_20320.1 Γ F G f g).2.2.2.2.2 P p
theorem deriv_eq_zero_lem {v v' : ∀ a, ι a} (d : PolynomialRingsNs280 Γ v) (d' : PolynomialRingsNs280 Γ v') : PolynomialRingsNs1076 Γ fun a => v a = v' a :=
  k.core_arithmetic_eq_lem_18562.2.1 Γ _ (((k.core_arithmetic_eq_lem_18274 Γ ι ι Γ.enc).2.2.2.2.2.2.1 v d).2.2.2.1 v' d')
theorem matrix_linear_le_lem_2338 {v : ∀ a, ι a} (d : PolynomialRingsNs280 Γ v) : PolynomialRingsNs280 Γ fun a => some (v a) := ((k.core_arithmetic_eq_lem_18274 Γ ι ι Γ.enc).2.2.2.2.2.2.1 v d).1
theorem MatrixLinearNs98 {w : ∀ a, Fin (N a) → ι a} {i : ∀ a, Fin (N a)} (d : PolynomialRingsNs280 Γ w) (d' : PolynomialRingsNs280 Γ i) : PolynomialRingsNs280 Γ fun a => w a (i a) := (k.core_arithmetic_eq_lem_18274 Γ ι ι N).2.2.2.2.2.1 w i d d'
theorem matrix_linear_eq_zero_of_norm_lem_2 (n : PolynomialRingsNs1072 Γ N) : SchemesCurvesNs588 Γ fun a => Fin (N a) := (k.core_arithmetic_eq_lem_18274 Γ (fun _ => Unit) (fun _ => Unit) N).2.1 n
theorem absDef_436 (t : SchemesCurvesNs588 Γ ι) (n : PolynomialRingsNs1072 Γ N) : SchemesCurvesNs588 Γ fun a => Fin (N a) → Option (ι a) :=
  ((k.core_arithmetic_eq_lem_18274 Γ (fun a => Option (ι a)) ι N).2.2.1 ((k.core_arithmetic_eq_lem_18274 Γ ι ι N).2.2.1 t).1).2.1 n
variable [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι)
include t
theorem core_arithmetic_prop_lem_8 {x : ∀ a, ι a → ℂ} (h : IsPolynomialRingsEqPred490 Γ x) : WittSubspaceNs282 Γ fun a => ∑ i, x a i := (k.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t x h).1
theorem sum_prod_mem_of_mvpoly_poly_lem {x : ∀ a, ι a → ℂ} (h : IsPolynomialRingsEqPred490 Γ x) : WittSubspaceNs282 Γ fun a => ∏ i, x a i := (k.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t x h).2.1
theorem polynomial_rings_eq_lem_3548 {P : ∀ a, ι a → Prop} (h : PolynomialRingsNs1076 (Γ.primeDef_258 ι) fun z => P z.1 z.2) : PolynomialRingsNs1076 Γ fun a => ∀ i, P a i := (k.core_arithmetic_eq_lem_18562.2.2 Γ ι t).1 P h
theorem IsIntegralExistsPred {P : ∀ a, (ι a → ℂ) → Prop} (h : PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 ι) fun z => P z.1 z.2) : PolynomialRingsNs1076 Γ fun a => ∀ x, P a x := ((k.core_arithmetic_eq_lem_18562.2.2 Γ ι t).2 P h).1
theorem core_arithmetic_le_lem_36 {w : ∀ a, Fin (N a) → Option (ι a)} (d : PolynomialRingsNs280 Γ w) {x : ∀ a, ι a → ℂ} (h : IsPolynomialRingsEqPred490 Γ x) : IsPolynomialRingsEqPred490 Γ fun a j => (w a j).elim 1 (x a) :=
  k.core_arithmetic_eq_lem_4396 (k.primeDef_258 fun a => Fin (N a)) (k.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t x h).2.2.1 (v := fun z => w z.1 z.2) (k.MatrixLinearNs98 (k.matrix_eq_lem_36 (k.primeDef_258 _) d) (k.convex_measure_eq_zero_lem_18 _))
theorem subsetEqualIndicator {P : ∀ a, MvPolynomial (ι a) ℂ} (p : CoreArithmeticNs1462 Γ P) : PolynomialRingsNs1076 Γ fun a => IsUnit (P a) :=
  polynomial_rings_eq_lem_4526 (fun a => mvpoly_poly_tot_deg_iff_lem_10 (P a)) (k.IsIntegralExistsPred t (P := fun a x => ¬ eval x (P a) = 0) (k.matrix_linear_not_lem (k.eq p.2 (k.coeff_eq_lem_2 _))))
variable (n : PolynomialRingsNs1072 Γ N)
include n
theorem prod_eq_lem_2 {w : ∀ a, Fin (N a) → Option (ι a)} (d : PolynomialRingsNs280 Γ w) {x : ∀ a, ι a → ℂ} (h : IsPolynomialRingsEqPred490 Γ x) : WittSubspaceNs282 Γ fun a => ∏ j, (w a j).elim 1 (x a) :=
  k.sum_prod_mem_of_mvpoly_poly_lem (k.matrix_linear_eq_zero_of_norm_lem_2 n) (k.core_arithmetic_le_lem_36 t d h)
theorem ev {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : IsPolynomialRingsEqPred490 Γ c) {x : ∀ a, ι a → ℂ} (h : IsPolynomialRingsEqPred490 Γ x) : WittSubspaceNs282 Γ fun a => eval (x a) (coreArithmeticDef_62 (c a)) :=
  combinatorics_graph_eq_lem_6196 (fun a => deriv_sum_prod_eq_lem_4 (c a) (x a)) (k.core_arithmetic_prop_lem_8 (k.absDef_436 t n) (x := fun a w => c a w * ∏ j, (w j).elim 1 (x a))
    (k.mul hc (k.prod_eq_lem_2 (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.primeDef_258 _) t) (k.matrix_eq_lem_36 (k.primeDef_258 _) n) (k.convex_measure_eq_zero_lem_18 _) (k.coreArithmeticDef_584 (k.primeDef_258 _) h))))
theorem tensorPower {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : IsPolynomialRingsEqPred490 Γ c) : CoreArithmeticNs1462 Γ fun a => coreArithmeticDef_62 (c a) :=
  ⟨⟨N, n, fun a => (nat_deg_iff_lem_12 _).2 ⟨c a, rfl⟩⟩, k.ev (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.polynomialRingsDef_562 ι) t) (k.matrix_eq_lem_36 (k.polynomialRingsDef_562 ι) n) (k.coreArithmeticDef_584 (k.polynomialRingsDef_562 ι) hc) (k.artin_galois_eq_zero_lem ι)⟩
theorem convexMeasureDef_34 {w : ∀ a, Fin (N a) → Option (ι a)} (d : PolynomialRingsNs280 Γ w) {j : ∀ a, Fin (N a)} (sum_eq_lem_1946 : PolynomialRingsNs280 Γ j) {i : ∀ a, ι a} (matrixDetMatrixDef_20 : PolynomialRingsNs280 Γ i) {x : ∀ a, ι a → ℂ} (h : IsPolynomialRingsEqPred490 Γ x) :
    WittSubspaceNs282 Γ fun a => ∏ l, if l = j a then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a) :=
  k.sum_prod_mem_of_mvpoly_poly_lem (k.matrix_linear_eq_zero_of_norm_lem_2 n) (x := fun a l => if l = j a then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a))
    (k.computable_eq_lem_50 (k.deriv_eq_zero_lem (k.convex_measure_eq_zero_lem_18 _) (k.matrix_eq_lem_36 (k.primeDef_258 _) sum_eq_lem_1946)) (k.computable_eq_lem_50 (k.deriv_eq_zero_lem (k.MatrixLinearNs98 (k.matrix_eq_lem_36 (k.primeDef_258 _) d) (k.convex_measure_eq_zero_lem_18 _)) (k.matrix_eq_lem_36 (k.primeDef_258 _) (k.matrix_linear_le_lem_2338 matrixDetMatrixDef_20))) (k.coreArithmeticDef_42 _) (k.coeff_eq_lem_2 _)) (k.core_arithmetic_le_lem_36 t d h))
theorem deriv_eq_lem_18 {w : ∀ a, Fin (N a) → Option (ι a)} (d : PolynomialRingsNs280 Γ w) {i : ∀ a, ι a} (matrixDetMatrixDef_20 : PolynomialRingsNs280 Γ i) {x : ∀ a, ι a → ℂ} (h : IsPolynomialRingsEqPred490 Γ x) :
    WittSubspaceNs282 Γ fun a => ∑ j, ∏ l, if l = j then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a) :=
  k.core_arithmetic_prop_lem_8 (k.matrix_linear_eq_zero_of_norm_lem_2 n) (x := fun a j => ∏ l, if l = j then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a))
    (k.convexMeasureDef_34 (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.primeDef_258 _) t) (k.matrix_eq_lem_36 (k.primeDef_258 _) n) (k.matrix_eq_lem_36 (k.primeDef_258 _) d) (k.convex_measure_eq_zero_lem_18 _) (k.matrix_eq_lem_36 (k.primeDef_258 _) matrixDetMatrixDef_20) (k.coreArithmeticDef_584 (k.primeDef_258 _) h))
theorem val_iff_lem_160 {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : IsPolynomialRingsEqPred490 Γ c) {i : ∀ a, ι a} (matrixDetMatrixDef_20 : PolynomialRingsNs280 Γ i) {x : ∀ a, ι a → ℂ} (h : IsPolynomialRingsEqPred490 Γ x) :
    WittSubspaceNs282 Γ fun a => eval (x a) (pderiv (i a) (coreArithmeticDef_62 (c a))) :=
  combinatorics_graph_eq_lem_6196 (fun a => deriv_sum_prod_eq_lem (c a) (i a) (x a)) (k.core_arithmetic_prop_lem_8 (k.absDef_436 t n)
    (x := fun a w => c a w * ∑ j, ∏ l, if l = j then (if w l = some (i a) then 1 else 0) else (w l).elim 1 (x a))
    (k.mul hc (k.deriv_eq_lem_18 (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.primeDef_258 _) t) (k.matrix_eq_lem_36 (k.primeDef_258 _) n) (k.convex_measure_eq_zero_lem_18 _) (k.matrix_eq_lem_36 (k.primeDef_258 _) matrixDetMatrixDef_20) (k.coreArithmeticDef_584 (k.primeDef_258 _) h))))
theorem statement_type_bridge {M : Γ.α → ℕ} (m : PolynomialRingsNs1072 Γ M) {w : ∀ a, Fin (N a) → Option (ι a)} (d : PolynomialRingsNs280 Γ w) {w' : ∀ a, Fin (M a) → Option (ι a)} (d' : PolynomialRingsNs280 Γ w') :
    PolynomialRingsNs1076 Γ fun a => ∀ x : ι a → ℂ, ∏ j, (w a j).elim 1 x = ∏ j, (w' a j).elim 1 x :=
  k.IsIntegralExistsPred t (P := fun a x => ∏ j, (w a j).elim 1 x = ∏ j, (w' a j).elim 1 x) (k.eq (k.prod_eq_lem_2 (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.polynomialRingsDef_562 ι) t) (k.matrix_eq_lem_36 (k.polynomialRingsDef_562 ι) n) (k.matrix_eq_lem_36 (k.polynomialRingsDef_562 ι) d) (k.artin_galois_eq_zero_lem ι))
    (k.prod_eq_lem_2 (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.polynomialRingsDef_562 ι) t) (k.matrix_eq_lem_36 (k.polynomialRingsDef_562 ι) m) (k.matrix_eq_lem_36 (k.polynomialRingsDef_562 ι) d') (k.artin_galois_eq_zero_lem ι)))
theorem IsCoreArithmeticLePred4 {M : Γ.α → ℕ} (m : PolynomialRingsNs1072 Γ M) {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : IsPolynomialRingsEqPred490 Γ c) {w : ∀ a, Fin (M a) → Option (ι a)} (d : PolynomialRingsNs280 Γ w) :
    WittSubspaceNs282 Γ fun a => ∑ w', if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w a j).elim 1 x then c a w' else 0 :=
  k.core_arithmetic_prop_lem_8 (k.absDef_436 t n) (x := fun a w' => if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w a j).elim 1 x then c a w' else 0)
    (k.computable_eq_lem_50 (k.statement_type_bridge (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.primeDef_258 _) t) (k.matrix_eq_lem_36 (k.primeDef_258 _) n) (k.matrix_eq_lem_36 (k.primeDef_258 _) m) (k.convex_measure_eq_zero_lem_18 _) (k.matrix_eq_lem_36 (k.primeDef_258 _) d)) hc (k.coeff_eq_lem_2 _))
theorem co {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : IsPolynomialRingsEqPred490 Γ c) {u : Γ.α → ℂ} (hu : WittSubspaceNs282 Γ u) : PolynomialRingsNs1076 Γ fun a => ∃ m, (coreArithmeticDef_62 (c a)).coeff m = u a :=
  have m : PolynomialRingsNs1072 Γ fun a => N a + 1 := (k.num.1 Γ N N n n).1 (fun a _ => a + 1) (Primrec.succ.comp Primrec.fst)
  polynomial_rings_eq_lem_4526 (fun a => prod_eq_of_coeff_sum_lem (c a) (u a)) (k.matrix_linear_not_lem (k.polynomial_rings_eq_lem_3548 (k.absDef_436 t m)
    (P := fun a w => ¬ u a = ∑ w', if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w j).elim 1 x then c a w' else 0)
    (k.matrix_linear_not_lem (k.eq (k.IsConvexMeasureExistsPred2 (k.primeDef_258 _) hu) (k.IsCoreArithmeticLePred4 (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.primeDef_258 _) t) (k.matrix_eq_lem_36 (k.primeDef_258 _) n) (k.matrix_eq_lem_36 (k.primeDef_258 _) m) (k.coreArithmeticDef_584 (k.primeDef_258 _) hc) (k.convex_measure_eq_zero_lem_18 _))))))
theorem rep {P : ∀ a, MvPolynomial (ι a) ℂ} (p : CoreArithmeticNs1462 Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {Φ : ∀ a, MvPolynomial (ι a) ℂ → Prop}
    (h : PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 fun a => Fin (N a) → Option (ι a)) fun z => Φ z.1 (coreArithmeticDef_62 z.2)) : PolynomialRingsNs1076 Γ fun a => Φ a (P a) :=
  polynomial_rings_eq_lem_4526 (fun a => polynomial_rings_eq_of_mvpoly_poly_lem_60 (d a) (Φ a)) (k.IsIntegralExistsPred (k.absDef_436 t n) (P := fun a c => ¬ ((∀ x, eval x (P a) = eval x (coreArithmeticDef_62 c)) ∧ ¬ Φ a (coreArithmeticDef_62 c))) (k.matrix_linear_not_lem (k.matrix_linear_eq_lem_6810
    (k.IsIntegralExistsPred (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.polynomialRingsDef_562 fun a => Fin (N a) → Option (ι a)) t) (P := fun z x => eval x (P z.1) = eval x (coreArithmeticDef_62 z.2))
      (k.eq (k.pp (k.polynomialRingsDef_562 _) p).2 (k.tensorPower (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.polynomialRingsDef_562 _) t) (k.matrix_eq_lem_36 (k.polynomialRingsDef_562 _) n) (k.artin_galois_eq_zero_lem _)).2)) (k.matrix_linear_not_lem h))))
theorem computable_abs_exists_lem {P Q : ∀ a, MvPolynomial (ι a) ℂ} (p : CoreArithmeticNs1462 Γ P) (q : CoreArithmeticNs1462 Γ Q) : PolynomialRingsNs1076 Γ fun a => ∀ c' : (Fin (N a) → Option (ι a)) → ℂ,
    ¬ ((∀ x, eval x (P a) = eval x (Q a) * eval x (coreArithmeticDef_62 c')) ∧ ¬ IsUnit (Q a) ∧ ¬ IsUnit (coreArithmeticDef_62 c')) :=
  have t' := k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.polynomialRingsDef_562 fun a => Fin (N a) → Option (ι a)) t
  have r := k.tensorPower t' (k.matrix_eq_lem_36 (k.polynomialRingsDef_562 _) n) (k.artin_galois_eq_zero_lem fun a => Fin (N a) → Option (ι a))
  k.IsIntegralExistsPred (k.absDef_436 t n) (P := fun a c' => ¬ ((∀ x, eval x (P a) = eval x (Q a) * eval x (coreArithmeticDef_62 c')) ∧ ¬ IsUnit (Q a) ∧ ¬ IsUnit (coreArithmeticDef_62 c'))) (k.matrix_linear_not_lem (k.matrix_linear_eq_lem_6810
    (k.IsIntegralExistsPred t' (P := fun z x => eval x (P z.1) = eval x (Q z.1) * eval x (coreArithmeticDef_62 z.2)) (k.eq (k.pp (k.polynomialRingsDef_562 _) p).2 (k.mul (k.pp (k.polynomialRingsDef_562 _) q).2 r.2)))
    (k.matrix_linear_eq_lem_6810 (k.matrix_linear_not_lem (k.subsetEqualIndicator t' (k.pp (k.polynomialRingsDef_562 _) q))) (k.matrix_linear_not_lem (k.subsetEqualIndicator t' r)))))
theorem deriv_sum_eq_of_coeff_lem {P : ∀ a, MvPolynomial (ι a) ℂ} (p : CoreArithmeticNs1462 Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {i : ∀ a, ι a} (matrixDetMatrixDef_20 : PolynomialRingsNs280 Γ i) {x : ∀ a, ι a → ℂ} (h : IsPolynomialRingsEqPred490 Γ x)
    {u : Γ.α → ℂ} (hu : WittSubspaceNs282 Γ u) : PolynomialRingsNs1076 Γ fun a => u a = eval (x a) (pderiv (i a) (P a)) :=
  k.rep t n p d (Φ := fun a R => u a = eval (x a) (pderiv (i a) R))
    (k.eq (k.IsConvexMeasureExistsPred2 (k.polynomialRingsDef_562 _) hu) (k.val_iff_lem_160 (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.polynomialRingsDef_562 _) t) (k.matrix_eq_lem_36 (k.polynomialRingsDef_562 _) n) (k.artin_galois_eq_zero_lem _) (k.matrix_eq_lem_36 (k.polynomialRingsDef_562 _) matrixDetMatrixDef_20) (k.coreArithmeticDef_584 (k.polynomialRingsDef_562 _) h)))
theorem mvpoly_poly_exists_lem_2 {P : ∀ a, MvPolynomial (ι a) ℂ} (p : CoreArithmeticNs1462 Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {u : Γ.α → ℂ} (hu : WittSubspaceNs282 Γ u) : PolynomialRingsNs1076 Γ fun a => ∃ m, (P a).coeff m = u a :=
  k.rep t n p d (Φ := fun a R => ∃ m, R.coeff m = u a) (k.co (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.polynomialRingsDef_562 _) t) (k.matrix_eq_lem_36 (k.polynomialRingsDef_562 _) n) (k.artin_galois_eq_zero_lem _) (k.IsConvexMeasureExistsPred2 (k.polynomialRingsDef_562 _) hu))
end PolynomialRingsNs556

theorem matrix_linear_eq_of_mvpoly_poly_lem_274 (mor : IsPolynomialRingsEqPred1008) (core_arithmetic_eq_lem_18562 : IsPolynomialRingsEqPred162) (core_arithmetic_eq_lem_18274 : IsPolynomialRingsIffPred30) (num : CoreArithmeticNs938) (core_arithmetic_eq_lem_20320 : IsSumProdEqPred4) : IsMvpolyPolyDerivIffPred2 := by
  intro Γ ι _ _ t
  have k : PolynomialRingsNs556 := ⟨mor, core_arithmetic_eq_lem_18562, core_arithmetic_eq_lem_18274, num, core_arithmetic_eq_lem_20320⟩
  refine ⟨fun N n => ⟨fun a R => nat_deg_iff_lem_12 R, fun c hc => k.tensorPower t n hc, fun a T h => abs_sum_le_of_matrix_det_lem T h⟩, fun P p => ?_⟩
  obtain ⟨N, n, d⟩ := p.1
  have m := k.polynomialRingsDef_562 (Γ := Γ.polynomialRingsDef_562 ι) fun _ => Unit
  have m' := k.polynomialRingsDef_562 (Γ := Γ) fun _ => Unit
  refine ⟨fun i matrixDetMatrixDef_20 => ⟨⟨N, n, fun a => (deriv_deg_le_of_mvpoly_poly_lem _ _).trans (d a)⟩, ?_⟩, k.mvpoly_poly_exists_lem_2 (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 m' t) (k.matrix_eq_lem_36 m' n) (k.pp m' p) (fun z => d z.1) (k.submoduleDef_8 Γ), ?_⟩
  · exact k.deriv_sum_eq_of_coeff_lem (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 m (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.polynomialRingsDef_562 ι) t)) (k.matrix_eq_lem_36 m (k.matrix_eq_lem_36 (k.polynomialRingsDef_562 ι) n)) (k.pp m (k.pp (k.polynomialRingsDef_562 ι) p)) (fun z => d z.1.1) (k.matrix_eq_lem_36 m (k.matrix_eq_lem_36 (k.polynomialRingsDef_562 ι) matrixDetMatrixDef_20))
      (k.coreArithmeticDef_584 m (k.artin_galois_eq_zero_lem ι)) (k.submoduleDef_8 _)
  · exact polynomial_rings_eq_lem_4526 (fun a => polynomial_rings_eq_of_mvpoly_poly_lem_780 (d a)) (k.matrix_linear_eq_lem_6810 (k.matrix_linear_not_lem (k.subsetEqualIndicator t p)) (k.IsIntegralExistsPred (k.absDef_436 t n) (P := fun a c => ∀ c' : (Fin (N a) → Option (ι a)) → ℂ,
      ¬ ((∀ x, eval x (P a) = eval x (coreArithmeticDef_62 c) * eval x (coreArithmeticDef_62 c')) ∧ ¬ IsUnit (coreArithmeticDef_62 c) ∧ ¬ IsUnit (coreArithmeticDef_62 c')))
      (k.computable_abs_exists_lem (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.polynomialRingsDef_562 _) t) (k.matrix_eq_lem_36 (k.polynomialRingsDef_562 _) n) (k.pp (k.polynomialRingsDef_562 _) p) (k.tensorPower (k.polynomial_rings_eq_of_mvpoly_poly_lem_1356 (k.polynomialRingsDef_562 _) t) (k.matrix_eq_lem_36 (k.polynomialRingsDef_562 _) n) (k.artin_galois_eq_zero_lem _)))))

end PolynomialRingsNs1080.PolynomialRingsNs310
