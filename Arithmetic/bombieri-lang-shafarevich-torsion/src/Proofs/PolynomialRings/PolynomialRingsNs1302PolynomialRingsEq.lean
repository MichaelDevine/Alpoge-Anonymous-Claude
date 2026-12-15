import Proofs.PolynomialRings.MatrixLinearNs1998InjTypeclass
set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080.PolynomialRingsNs1302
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
end PolynomialRingsNs1080.PolynomialRingsNs1302
