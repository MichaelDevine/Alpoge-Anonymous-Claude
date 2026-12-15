import Proofs.PolynomialRings.MatrixLinearNs1998InjTypeclass
set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998
variable {Γ Δ Θ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {P Q : Γ.α → Prop} {ι κ : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, InjTypeclass (κ a)] {N : Γ.α → ℕ}
theorem polynomial_rings_eq_lem_78 (h : PolynomialRingsNs1076 Γ P) (e : ∀ a, P a ↔ Q a) : PolynomialRingsNs1076 Γ Q := h.imp fun _ k => ⟨k.1, fun a => (e a).symm.trans (k.2 a)⟩
theorem IsAbelianHeightsLePred24 (c : ℕ) : PolynomialRingsNs1072 Γ fun _ => c := ⟨fun _ => c, Primrec.const c, fun _ => rfl⟩
theorem polynomial_rings_eq_lem_4378 (h : PolynomialRingsNs1072 Γ N) : PolynomialRingsNs1072 Γ fun a => N a + 1 := h.elim fun g k => ⟨fun x => g x + 1, Primrec.succ.comp k.1, fun a => congrArg (· + 1) (k.2 a)⟩
variable (K : ArtinGaloisNs206)
include K
theorem polynomial_rings_eq_lem_2 (h : PolynomialRingsNs1076 Γ P) : PolynomialRingsNs1076 Γ fun a => ¬ P a := (K.core_arithmetic_eq_lem_18562.1 Γ P P h).1
theorem matrix_linear_eq_lem_6810 (h : PolynomialRingsNs1076 Γ P) (h' : PolynomialRingsNs1076 Γ Q) : PolynomialRingsNs1076 Γ fun a => P a ∧ Q a := (K.core_arithmetic_eq_lem_18562.1 Γ P Q h).2 h'
theorem IsSubmoduleAbsExistsPred2 (h : PolynomialRingsNs1076 Γ P) (h' : PolynomialRingsNs1076 Γ Q) : PolynomialRingsNs1076 Γ fun a => P a → Q a := polynomial_rings_eq_lem_78 (polynomial_rings_eq_lem_2 K (matrix_linear_eq_lem_6810 K h (polynomial_rings_eq_lem_2 K h'))) fun _ => by tauto
theorem le {M : Γ.α → ℕ} (h : PolynomialRingsNs1072 Γ N) (h' : PolynomialRingsNs1072 Γ M) : PolynomialRingsNs1076 Γ fun a => N a ≤ M a := K.core_arithmetic_eq_lem_18562.2.1 _ _ ((K.num.1 Γ N M h h').2.2.2 _ Primrec.nat_le)
theorem subsetEqualIndicator : SchemesCurvesNs588 Γ fun _ => Unit := (K.core_arithmetic_eq_lem_18274 Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem polynomial_rings_eq_lem_74 (h : PolynomialRingsNs1072 Γ N) : SchemesCurvesNs588 Γ fun a => Fin (N a + 1) := (K.core_arithmetic_eq_lem_18274 Γ (fun _ => Unit) (fun _ => Unit) _).2.1 (polynomial_rings_eq_lem_4378 h)
theorem matrix_linear_le_lem_2338 (h : SchemesCurvesNs588 Γ ι) (h' : SchemesCurvesNs588 Γ κ) : SchemesCurvesNs588 Γ fun a => ι a ⊕ κ a := (((K.core_arithmetic_eq_lem_18274 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem polynomial_rings_eq_lem : ArtinGaloisNs82 Γ (Γ.primeDef_258 ι) Sigma.fst := (K.mor Γ ι).2.1
theorem matrix_linear_eq_lem_120 : ArtinGaloisNs82 Γ (Γ.polynomialRingsDef_562 ι) Sigma.fst := (K.mor Γ ι).2.2.1
theorem polynomial_rings_eq_lem_2610 : IsPolynomialRingsEqPred490 (Γ.polynomialRingsDef_562 ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
theorem computable_eq_lem_48 (m : ArtinGaloisNs82 Γ Δ σ) (m' : ArtinGaloisNs82 Δ Θ τ) : ArtinGaloisNs82 Γ Θ fun c => σ (τ c) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem polynomial_rings_eq_lem_4466 (m : ArtinGaloisNs82 Γ Δ σ) (h : PolynomialRingsNs1076 Γ P) : PolynomialRingsNs1076 Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem polynomial_rings_eq_lem_48 (m : ArtinGaloisNs82 Γ Δ σ) {F : Γ.α → ℂ} (h : WittSubspaceNs282 Γ F) : WittSubspaceNs282 Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem polynomial_rings_eq_lem_72 (m : ArtinGaloisNs82 Γ Δ σ) (h : SchemesCurvesNs588 Γ ι) : SchemesCurvesNs588 Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem mvpoly_poly_eq_lem_1152 (m : ArtinGaloisNs82 Γ Δ σ) (h : PolynomialRingsNs1072 Γ N) : PolynomialRingsNs1072 Δ fun b => N (σ b) := ((K.mor Γ fun _ => ℕ).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 N h
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1356 (m : ArtinGaloisNs82 Γ Δ σ) {A : ∀ a, MvPolynomial (ι a) ℂ} (h : CoreArithmeticNs1462 Γ A) : CoreArithmeticNs1462 Δ fun b => A (σ b) :=
  ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem primeDef_258 (m : ArtinGaloisNs82 Γ Δ σ) {v : ∀ b, ι (σ b)} (h : PolynomialRingsNs280 Δ v) : ArtinGaloisNs82 (Γ.primeDef_258 ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v h
variable {S T : ∀ a, Set (ι a → ℂ)} {x y : ∀ a, ι a → ℂ}
theorem matrix_linear_le_lem_32 (m : ArtinGaloisNs82 Γ Δ σ) (h : AbelianHeightsNs16 Γ S) : AbelianHeightsNs16 Δ fun b => S (σ b) := polynomial_rings_eq_lem_4466 K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h
theorem polynomialRingsDef_562 (m : ArtinGaloisNs82 Γ Δ σ) (h : IsPolynomialRingsEqPred490 Γ x) : IsPolynomialRingsEqPred490 Δ fun b => x (σ b) :=
  polynomial_rings_eq_lem_48 K (primeDef_258 K (computable_eq_lem_48 K m (polynomial_rings_eq_lem K (ι := fun b => ι (σ b)))) (K.mor Δ fun b => ι (σ b)).2.2.2.1) h
theorem polynomial_rings_eq_lem_1228 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : IsPolynomialRingsEqPred490 Γ p) : IsPolynomialRingsEqPred490 Γ fun a => p a ∘ .inl :=
  polynomial_rings_eq_lem_48 K (primeDef_258 K (ι := fun a => ι a ⊕ κ a) (polynomial_rings_eq_lem K (ι := ι))
    ((K.core_arithmetic_eq_lem_18274 (Γ.primeDef_258 ι) (fun z => ι z.1) (fun z => κ z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ ι).2.2.2.1).2.1) h
theorem combinatoricsGraphDef_34 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : IsPolynomialRingsEqPred490 Γ p) : IsPolynomialRingsEqPred490 Γ fun a => p a ∘ .inr :=
  polynomial_rings_eq_lem_48 K (primeDef_258 K (ι := fun a => ι a ⊕ κ a) (polynomial_rings_eq_lem K (ι := κ))
    ((K.core_arithmetic_eq_lem_18274 (Γ.primeDef_258 κ) (fun z => κ z.1) (fun z => ι z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ κ).2.2.2.1).2.2.1) h
theorem MatrixLinearSizeNs {F : Γ.α → ℂ} (h : WittSubspaceNs282 Γ F) : PolynomialRingsNs1076 Γ fun a => F a = 0 :=
  polynomial_rings_eq_lem_78 (K.core_arithmetic_eq_lem_20320.1 Γ _ _ h (K.core_arithmetic_eq_lem_20320.1 Γ F F h h).2.2.2.1).1 fun _ => by rw [sub_self]
variable [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι)
include t
theorem polynomial_rings_exists_lem_10 {R : ∀ a, (ι a → ℂ) → Prop} (h : PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 ι) fun z => R z.1 z.2) : PolynomialRingsNs1076 Γ fun a => ∀ x, R a x := ((K.core_arithmetic_eq_lem_18562.2.2 Γ ι t).2 R h).1
theorem ex {R : ∀ a, (ι a → ℂ) → Prop} (h : PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 ι) fun z => R z.1 z.2) : PolynomialRingsNs1076 Γ fun a => ∃ x, R a x :=
  polynomial_rings_eq_lem_78 (polynomial_rings_eq_lem_2 K (polynomial_rings_exists_lem_10 K t (R := fun a x => ¬ R a x) (polynomial_rings_eq_lem_2 K h))) fun _ => not_forall_not
theorem polynomial_rings_mem_lem_312 (h : AbelianHeightsNs16 Γ S) (v : IsPolynomialRingsEqPred490 Γ x) : PolynomialRingsNs1076 Γ fun a => x a ∈ S a := ((K.core_arithmetic_eq_lem_18562.2.2 Γ ι t).2 (fun a x => x ∈ S a) h).2 x v
theorem abs_ne_zero_lem_124 (h : IsPolynomialRingsEqPred490 Γ x) (h' : IsPolynomialRingsEqPred490 Γ y) : PolynomialRingsNs1076 Γ fun a => x a = y a :=
  polynomial_rings_eq_lem_78 ((K.core_arithmetic_eq_lem_18562.2.2 Γ ι t).1 (fun a i => x a i = y a i) (K.core_arithmetic_eq_lem_20320.1 _ _ _ h h').1) fun _ => funext_iff.symm
theorem nz : AbelianHeightsNs16 Γ fun a => {x : ι a → ℂ | x ≠ 0} :=
  polynomial_rings_eq_lem_2 K (polynomial_rings_eq_lem_78 ((K.core_arithmetic_eq_lem_18562.2.2 (Γ.polynomialRingsDef_562 ι) _ (polynomial_rings_eq_lem_72 K (matrix_linear_eq_lem_120 K) t)).1 (fun z i => z.2 i = 0) (MatrixLinearSizeNs K (polynomial_rings_eq_lem_2610 K))) fun _ => funext_iff.symm)
theorem artin_galois_le_lem_2234 (h : AbelianHeightsNs16 Γ S) (h' : AbelianHeightsNs16 Γ T) : PolynomialRingsNs1076 Γ fun a => S a ⊆ T a := polynomial_rings_exists_lem_10 K t (R := fun a x => x ∈ S a → x ∈ T a) (IsSubmoduleAbsExistsPred2 K h h')
theorem polynomial_rings_eq_lem_2330 (h : AbelianHeightsNs16 Γ S) (h' : AbelianHeightsNs16 Γ T) : PolynomialRingsNs1076 Γ fun a => S a = T a := polynomial_rings_eq_lem_78 (matrix_linear_eq_lem_6810 K (artin_galois_le_lem_2234 K t h h') (artin_galois_le_lem_2234 K t h' h)) fun _ => Set.Subset.antisymm_iff.symm
theorem linearRecurrenceDef {z : ∀ a, κ a → ℂ} (h : IsPolynomialRingsEqPred490 Γ x) (h' : IsPolynomialRingsEqPred490 Γ z) : IsPolynomialRingsEqPred490 Γ fun a => Sum.elim (x a) (z a) := (K.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t x h).2.2.2.1 κ z h'
theorem polynomial_rings_eq_lem_4404 [∀ a, Fintype (κ a)] (t' : SchemesCurvesNs588 Γ κ) {φ : ∀ a, (ι a → ℂ) → κ a → ℂ} (h : AbelianHeightsNs16 Γ S) (v : IsPolynomialRingsEqPred490 (Γ.polynomialRingsDef_562 ι) fun z => φ z.1 z.2) :
    AbelianHeightsNs16 Γ fun a => φ a '' S a :=
  ex K (Γ := Γ.polynomialRingsDef_562 κ) (polynomial_rings_eq_lem_72 K (matrix_linear_eq_lem_120 K) t) (R := fun z x => x ∈ S z.1 ∧ φ z.1 x = z.2) (matrix_linear_eq_lem_6810 K (matrix_linear_le_lem_32 K (matrix_linear_eq_lem_120 K) h)
    (abs_ne_zero_lem_124 K (polynomial_rings_eq_lem_72 K (computable_eq_lem_48 K (matrix_linear_eq_lem_120 K) (matrix_linear_eq_lem_120 K)) t') (polynomialRingsDef_562 K ((K.mor Γ ι).2.2.2.2.2 (Γ.polynomialRingsDef_562 κ) _ (matrix_linear_eq_lem_120 K)).2.2.1 v) (polynomialRingsDef_562 K (matrix_linear_eq_lem_120 K) (polynomial_rings_eq_lem_2610 K))))
end SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998
variable {Γ Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, InjTypeclass (κ a)] {n u : Γ.α → ℕ} {F G : Γ.α → ℂ} {x : ∀ a, ι a → ℂ} {P Q : Γ.α → Prop}
def CombinatoricsGraphNs978 (Γ : CoreArithmeticNs2664) {ι κ : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, InjTypeclass (κ a)] (x : ∀ a, κ a → ι a → ℂ) : Prop := IsPolynomialRingsEqPred490 Γ fun a (p : κ a × ι a) => x a p.1 p.2
theorem supp_coeff_eq_lem_16 {T : Type} [InjTypeclass T] (i : T) : PolynomialRingsNs280 Γ (ι := fun _ => T) fun _ => i := ⟨fun _ => InjTypeclass.cd i, Primrec.const _, fun _ => rfl⟩
variable (K : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206)
include K
theorem polynomial_rings_eq_lem_5142 : ArtinGaloisNs82 Γ Γ fun a => a := (K.mor Γ fun _ => Unit).1
theorem polynomial_rings_eq_lem_7058 : PolynomialRingsNs280 (Γ.primeDef_258 ι) fun z => z.2 := (K.mor Γ ι).2.2.2.1
theorem polynomial_rings_eq_lem_3682 (m : ArtinGaloisNs82 Γ Δ σ) {v : ∀ a, ι a} (h : PolynomialRingsNs280 Γ v) : PolynomialRingsNs280 Δ fun b => v (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 v h
theorem polynomial_rings_eq_lem_126 (m : ArtinGaloisNs82 Γ Δ σ) (v : IsPolynomialRingsEqPred490 Γ x) {i : ∀ b, ι (σ b)} (h : PolynomialRingsNs280 Δ i) : WittSubspaceNs282 Δ fun b => x (σ b) (i b) := polynomial_rings_eq_lem_48 K (primeDef_258 K m h) v
theorem polynomial_rings_eq_lem_6170 (v : IsPolynomialRingsEqPred490 Γ x) {i : ∀ a, ι a} (h : PolynomialRingsNs280 Γ i) : WittSubspaceNs282 Γ fun a => x a (i a) := polynomial_rings_eq_lem_126 K (polynomial_rings_eq_lem_5142 K) v h
theorem polynomial_rings_eq_lem_6518 (h : PolynomialRingsNs1072 Γ n) : SchemesCurvesNs588 Γ fun a => Fin (n a) := (K.core_arithmetic_eq_lem_18274 Γ (fun _ => Unit) (fun _ => Unit) _).2.1 h
theorem polynomial_rings_eq_lem_3542 (h : SchemesCurvesNs588 Γ ι) : SchemesCurvesNs588 Γ fun a => Option (ι a) := ((K.core_arithmetic_eq_lem_18274 Γ ι ι fun _ => 0).2.2.1 h).1
theorem polynomial_rings_eq_lem_5946 (h : SchemesCurvesNs588 Γ ι) (h' : SchemesCurvesNs588 Γ κ) : SchemesCurvesNs588 Γ fun a => ι a × κ a := (((K.core_arithmetic_eq_lem_18274 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').1
theorem polynomial_rings_iff_lem_472 (t : SchemesCurvesNs588 Γ ι) (h : PolynomialRingsNs1072 Γ n) : SchemesCurvesNs588 Γ fun a => Fin (n a) → ι a := ((K.core_arithmetic_eq_lem_18274 Γ ι ι n).2.2.1 t).2.1 h
theorem polynomial_rings_iff_lem_508 {v : ∀ a, Fin (n a)} : PolynomialRingsNs280 Γ v ↔ PolynomialRingsNs1072 Γ fun a => (v a).1 := (K.core_arithmetic_eq_lem_18274 Γ (fun _ => Unit) (fun _ => Unit) n).2.2.2.1 v
theorem polynomial_rings_iff_lem_404 {v : ∀ a, ι a × κ a} : PolynomialRingsNs280 Γ v ↔ (PolynomialRingsNs280 Γ fun a => (v a).1) ∧ PolynomialRingsNs280 Γ fun a => (v a).2 := (K.core_arithmetic_eq_lem_18274 Γ ι κ fun _ => 0).2.2.2.2.1 v
theorem polynomial_rings_eq_lem_32 {i : ∀ a, ι a} {j : ∀ a, κ a} (h : PolynomialRingsNs280 Γ i) (h' : PolynomialRingsNs280 Γ j) : PolynomialRingsNs280 Γ fun a => (i a, j a) := (polynomial_rings_iff_lem_404 K (v := fun a => (i a, j a))).2 ⟨h, h'⟩
theorem polynomial_rings_eq_lem_4566 {w : ∀ a, Fin (n a) → ι a} {i : ∀ a, Fin (n a)} (h : PolynomialRingsNs280 Γ w) (h' : PolynomialRingsNs280 Γ i) : PolynomialRingsNs280 Γ fun a => w a (i a) :=
  (K.core_arithmetic_eq_lem_18274 Γ ι ι n).2.2.2.2.2.1 w i h h'
theorem polynomial_rings_eq_lem_4384 (h : PolynomialRingsNs1072 Γ n) (h' : PolynomialRingsNs1072 Γ u) : PolynomialRingsNs1072 Γ fun a => n a + u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_add
theorem polynomial_rings_eq_lem_2374 (h : PolynomialRingsNs1072 Γ n) (h' : PolynomialRingsNs1072 Γ u) : PolynomialRingsNs1072 Γ fun a => n a * u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_mul
theorem polynomial_rings_eq_lem_6732 (h : PolynomialRingsNs1072 Γ n) (h' : PolynomialRingsNs1072 Γ u) : PolynomialRingsNs1072 Γ fun a => n a ^ u a := (K.num.1 Γ n u h h').2.1
theorem polynomial_rings_eq_lem_3544 (h : WittSubspaceNs282 Γ F) (h' : WittSubspaceNs282 Γ G) : PolynomialRingsNs1076 Γ fun a => F a = G a := (K.core_arithmetic_eq_lem_20320.1 Γ F G h h').1
theorem polynomial_rings_eq_lem_5404 (h : WittSubspaceNs282 Γ F) (h' : WittSubspaceNs282 Γ G) : WittSubspaceNs282 Γ fun a => F a * G a := (K.core_arithmetic_eq_lem_20320.1 Γ F G h h').2.2.1
theorem polynomial_rings_eq_lem_6250 (h : WittSubspaceNs282 Γ F) (h' : PolynomialRingsNs1072 Γ n) : WittSubspaceNs282 Γ fun a => F a ^ n a := (K.core_arithmetic_eq_lem_20320.1 Γ F F h h).2.2.2.2.1 n h'
theorem polynomial_rings_iff_lem_22 (h : PolynomialRingsNs1076 Γ P) (h' : PolynomialRingsNs1076 Γ Q) : PolynomialRingsNs1076 Γ fun a => P a ∨ Q a := polynomial_rings_eq_lem_78 (IsSubmoduleAbsExistsPred2 K (polynomial_rings_eq_lem_2 K h) h') fun _ => or_iff_not_imp_left.symm
theorem polynomial_rings_iff_lem_484 (h : PolynomialRingsNs1076 Γ P) (h' : PolynomialRingsNs1076 Γ Q) : PolynomialRingsNs1076 Γ fun a => P a ↔ Q a := polynomial_rings_eq_lem_78 (matrix_linear_eq_lem_6810 K (IsSubmoduleAbsExistsPred2 K h h') (IsSubmoduleAbsExistsPred2 K h' h)) fun _ => iff_def.symm
theorem polynomial_rings_mem_lem_382 (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ i : ∀ b, ι (σ b), PolynomialRingsNs280 Δ i → WittSubspaceNs282 Δ fun b => x (σ b) (i b)) : IsPolynomialRingsEqPred490 Γ x := h _ _ (polynomial_rings_eq_lem K) _ (polynomial_rings_eq_lem_7058 K)
theorem polynomial_rings_eq_lem_4626 {S : ∀ a, Set (ι a → ℂ)} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, IsPolynomialRingsEqPred490 Δ x → PolynomialRingsNs1076 Δ fun b => x b ∈ S (σ b)) : AbelianHeightsNs16 Γ S :=
  h _ _ (matrix_linear_eq_lem_120 K) _ (polynomial_rings_eq_lem_2610 K)
theorem polynomial_rings_eq_lem_6344 {x : ∀ a, κ a → ι a → ℂ} (m : ArtinGaloisNs82 Γ Δ σ) (h : CombinatoricsGraphNs978 Γ x) : CombinatoricsGraphNs978 Δ fun b => x (σ b) := by
  unfold CombinatoricsGraphNs978 at h ⊢
  exact (polynomialRingsDef_562 K m h :)
theorem polynomial_rings_eq_lem_1592 {x : ∀ a, κ a → ι a → ℂ} (h : CombinatoricsGraphNs978 Γ x) {j : ∀ a, κ a} (hj : PolynomialRingsNs280 Γ j) : IsPolynomialRingsEqPred490 Γ fun a => x a (j a) := by
  unfold CombinatoricsGraphNs978 at h
  exact polynomial_rings_mem_lem_382 K (x := fun a => x a (j a)) fun _ _ m _ hi => (polynomial_rings_eq_lem_126 K m h (polynomial_rings_eq_lem_32 K (polynomial_rings_eq_lem_3682 K m hj) hi) :)
theorem polynomial_rings_exists_lem_118 (hn : PolynomialRingsNs1072 Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ m, PolynomialRingsNs1072 Δ m → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (m b)) : PolynomialRingsNs1076 Γ fun a => ∃ m ≤ n a, Φ a m :=
  (K.bdd Γ _ (subsetEqualIndicator K) n hn).1 Φ (h _ _ (polynomial_rings_eq_lem K) _ (polynomial_rings_eq_lem_7058 K))
theorem polynomial_rings_exists_lem_512 {Φ : Γ.α → ℂ → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ c, WittSubspaceNs282 Δ c → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (c b)) : PolynomialRingsNs1076 Γ fun a => ∃ c, Φ a c :=
  polynomial_rings_eq_lem_78 (ex K (subsetEqualIndicator K) (R := fun a x => Φ a (x ())) (h _ _ (matrix_linear_eq_lem_120 K) _ (polynomial_rings_eq_lem_126 K (polynomial_rings_eq_lem_5142 K) (polynomial_rings_eq_lem_2610 K (Γ := Γ) (ι := fun _ => Unit)) (i := fun _ => ())
    ⟨fun _ => 0, Primrec.const 0, fun _ => rfl⟩ :)))
    fun _ => ⟨fun ⟨_, k⟩ => ⟨_, k⟩, fun ⟨c, k⟩ => ⟨fun _ => c, k⟩⟩
theorem polynomial_rings_eq_lem_1726 {Φ : Γ.α → ℂ → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ c, WittSubspaceNs282 Δ c → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (c b)) : PolynomialRingsNs1076 Γ fun a => ∀ c, Φ a c :=
  polynomial_rings_eq_lem_78 (polynomial_rings_eq_lem_2 K (polynomial_rings_exists_lem_512 K (Φ := fun a c => ¬ Φ a c) fun Δ σ m c hc => polynomial_rings_eq_lem_2 K (h Δ σ m c hc))) fun _ => not_exists_not
section
variable [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι)
include t
theorem polynomial_rings_exists_lem_342 {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ i : ∀ b, ι (σ b), PolynomialRingsNs280 Δ i → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (i b)) : PolynomialRingsNs1076 Γ fun a => ∀ i, Φ a i :=
  (K.core_arithmetic_eq_lem_18562.2.2 Γ ι t).1 Φ (h _ _ (polynomial_rings_eq_lem K) _ (polynomial_rings_eq_lem_7058 K))
theorem polynomial_rings_exists_lem_34 {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ i : ∀ b, ι (σ b), PolynomialRingsNs280 Δ i → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (i b)) : PolynomialRingsNs1076 Γ fun a => ∃ i, Φ a i :=
  polynomial_rings_eq_lem_78 (polynomial_rings_eq_lem_2 K (polynomial_rings_exists_lem_342 K t (Φ := fun a i => ¬ Φ a i) fun Δ σ m i hi => polynomial_rings_eq_lem_2 K (h Δ σ m i hi))) fun _ => not_forall_not
theorem artin_galois_iff_of_mvpoly_poly_lem_62 {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, IsPolynomialRingsEqPred490 Δ x → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (x b)) : PolynomialRingsNs1076 Γ fun a => ∃ x, Φ a x :=
  ex K t (h _ _ (matrix_linear_eq_lem_120 K) _ (polynomial_rings_eq_lem_2610 K))
theorem sum_eq_lem_680 {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, IsPolynomialRingsEqPred490 Δ x → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (x b)) : PolynomialRingsNs1076 Γ fun a => ∀ x, Φ a x :=
  polynomial_rings_exists_lem_10 K t (h _ _ (matrix_linear_eq_lem_120 K) _ (polynomial_rings_eq_lem_2610 K))
theorem sum_prod_eq_lem_114 {Φ : ∀ a, ι a → ℂ} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ i : ∀ b, ι (σ b), PolynomialRingsNs280 Δ i → WittSubspaceNs282 Δ fun b => Φ (σ b) (i b)) : WittSubspaceNs282 Γ fun a => ∑ i, Φ a i :=
  (K.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t Φ (polynomial_rings_mem_lem_382 K h)).1
theorem prod_eq_lem_460 {Φ : ∀ a, ι a → ℂ} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ i : ∀ b, ι (σ b), PolynomialRingsNs280 Δ i → WittSubspaceNs282 Δ fun b => Φ (σ b) (i b)) : WittSubspaceNs282 Γ fun a => ∏ i, Φ a i :=
  (K.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t Φ (polynomial_rings_mem_lem_382 K h)).2.1
theorem polynomial_rings_eq_lem_5570 {φ : ∀ a, (ι a → ℂ) → ι a → ℂ} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, IsPolynomialRingsEqPred490 Δ x → IsPolynomialRingsEqPred490 Δ fun b => φ (σ b) (x b)) (hn : PolynomialRingsNs1072 Γ n) (hx : IsPolynomialRingsEqPred490 Γ x) :
    IsPolynomialRingsEqPred490 Γ fun a => (φ a)^[n a] (x a) := (K.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t x hx).2.2.2.2.2 φ n (h _ _ (matrix_linear_eq_lem_120 K) _ (polynomial_rings_eq_lem_2610 K)) hn
theorem polynomial_rings_eq_zero_lem_130 (hx : IsPolynomialRingsEqPred490 Γ x) : PolynomialRingsNs1076 Γ fun a => x a = 0 :=
  polynomial_rings_eq_lem_78 (polynomial_rings_exists_lem_342 K t (Φ := fun a i => x a i = 0) fun _ _ m _ hi => (MatrixLinearSizeNs K (polynomial_rings_eq_lem_126 K m hx hi) :)) fun _ => ⟨fun h => _root_.funext h, fun h i => congrFun h i⟩
theorem polynomial_rings_eq_lem_2478 {y : ∀ a, ι a → ℂ} (hx : IsPolynomialRingsEqPred490 Γ x) (hy : IsPolynomialRingsEqPred490 Γ y) : PolynomialRingsNs1076 Γ fun a => ∃ c : ℂ, y a = c • x a :=
  polynomial_rings_eq_lem_78 (polynomial_rings_exists_lem_512 K (Φ := fun a c => ∀ i, y a i = c * x a i) fun Δ σ m c hc =>
           polynomial_rings_exists_lem_342 K (polynomial_rings_eq_lem_72 K m t) (Φ := fun b i => y (σ b) i = c b * x (σ b) i) fun _ _ m' _ hi =>
             (polynomial_rings_eq_lem_3544 K (polynomial_rings_eq_lem_126 K m' (polynomialRingsDef_562 K m hy) hi) (polynomial_rings_eq_lem_5404 K (polynomial_rings_eq_lem_48 K m' hc) (polynomial_rings_eq_lem_126 K m' (polynomialRingsDef_562 K m hx) hi)) :))
    fun _ => exists_congr fun _ => ⟨fun h => _root_.funext h, fun h i => congrFun h i⟩
variable [∀ a, Fintype (κ a)] (t' : SchemesCurvesNs588 Γ κ)
include t'
theorem polynomial_rings_eq_lem_4062 {Φ : ∀ a, (κ a → ι a → ℂ) → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    CombinatoricsGraphNs978 Δ x → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (x b)) : PolynomialRingsNs1076 Γ fun a => ∀ x, Φ a x :=
  polynomial_rings_eq_lem_78 (sum_eq_lem_680 K (polynomial_rings_eq_lem_5946 K t' t) (Φ := fun a y => Φ a fun j i => y (j, i)) fun Δ σ m y hy => h Δ σ m (fun b j i => y b (j, i)) hy)
    fun _ => ⟨fun H x => H fun p => x p.1 p.2, fun H _ => H _⟩
theorem polynomial_rings_exists_lem_846 {Φ : ∀ a, (κ a → ι a → ℂ) → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    CombinatoricsGraphNs978 Δ x → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (x b)) : PolynomialRingsNs1076 Γ fun a => ∃ x, Φ a x :=
  polynomial_rings_eq_lem_78 (polynomial_rings_eq_lem_2 K (polynomial_rings_eq_lem_4062 K t t' (Φ := fun a x => ¬ Φ a x) fun Δ σ m x hx => polynomial_rings_eq_lem_2 K (h Δ σ m x hx))) fun _ => not_forall_not
end
theorem prod_eq_lem_534 (hn : PolynomialRingsNs1072 Γ n) (hx : IsPolynomialRingsEqPred490 Γ x) {w : ∀ a, Fin (n a) → ι a} (hw : PolynomialRingsNs280 Γ w) : WittSubspaceNs282 Γ fun a => ∏ i, x a (w a i) :=
  prod_eq_lem_460 K (polynomial_rings_eq_lem_6518 K hn) (Φ := fun a i => x a (w a i)) fun _ _ m _ hi => (polynomial_rings_eq_lem_126 K m hx (polynomial_rings_eq_lem_4566 K (polynomial_rings_eq_lem_3682 K m hw) hi) :)
theorem sum_prod_eq_lem_72 [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι) (hn : PolynomialRingsNs1072 Γ n) (hx : IsPolynomialRingsEqPred490 Γ x) {c : ∀ a, (Fin (n a) → ι a) → ℂ} (hc : IsPolynomialRingsEqPred490 Γ c) :
    WittSubspaceNs282 Γ fun a => ∑ w, c a w * ∏ i, x a (w i) :=
  sum_prod_eq_lem_114 K (polynomial_rings_iff_lem_472 K t hn) (Φ := fun a w => c a w * ∏ i, x a (w i)) fun _ _ m _ hw => by
    have h1 := polynomial_rings_eq_lem_126 K m hc hw
    have h2 := prod_eq_lem_534 K (mvpoly_poly_eq_lem_1152 K m hn) (polynomialRingsDef_562 K m hx) hw
    exact (polynomial_rings_eq_lem_5404 K h1 h2 :)
theorem polynomial_rings_eq_lem_5014 {g : ∀ a, ι a × κ a → ℂ} (v : IsPolynomialRingsEqPred490 Γ g) {i : ∀ a, ι a} (h : PolynomialRingsNs280 Γ i) : IsPolynomialRingsEqPred490 Γ fun a p => g a (i a, p) :=
  polynomial_rings_eq_lem_1592 K (x := fun a i p => g a (i, p)) v h
end SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262
