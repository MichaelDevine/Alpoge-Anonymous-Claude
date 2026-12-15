import Proofs.PolynomialRings.MatrixLinearNs1998InjTypeclass
import Proofs.CoreArithmetic.CoreArithmeticNs3764CoreArithmeticNe

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PolynomialRingsNs1080.CoreArithmeticNs3764
open PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.MatrixLinearNs1998.InjTypeclass

structure K : Prop where
  mor : IsPolynomialRingsEqPred1008
  core_arithmetic_eq_lem_18562 : IsPolynomialRingsEqPred162
  core_arithmetic_eq_lem_18274 : IsPolynomialRingsIffPred30
  num : CoreArithmeticNs938
abbrev U (Γ : CoreArithmeticNs2664) : CoreArithmeticNs2664 := Γ.polynomialRingsDef_562 fun _ => Unit
abbrev N (Γ : CoreArithmeticNs2664) : CoreArithmeticNs2664 := Γ.primeDef_258 fun _ => ℕ
variable {Γ Δ Θ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, InjTypeclass (κ a)] {P Q : Γ.α → Prop} {F G H : Γ.α → ℂ}
theorem polynomial_rings_eq_lem_78 (h : PolynomialRingsNs1076 Γ P) (e : ∀ a, Q a ↔ P a) : PolynomialRingsNs1076 Γ Q := h.imp fun _ h => ⟨h.1, fun a => (e a).trans (h.2 a)⟩
theorem matrix_linear_le_lem_368 (h : WittSubspaceNs282 Γ F) (e : ∀ a, G a = F a) : WittSubspaceNs282 Γ G := by rw [show G = F from funext e]; exact h
theorem core_arithmetic_eq_lem_12164 {v : ∀ a, ι a} (h : PolynomialRingsNs280 Γ v) (v' : ∀ a, κ a) {g : ℕ → ℕ} (hg : Primrec g) (e : ∀ a, cd (v' a) = g (cd (v a))) : PolynomialRingsNs280 Γ v' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨fun n => g (f n), hg.comp h1, fun a => (e a).trans (congrArg g (h2 a))⟩
theorem convex_measure_eq_zero_lem_18 (v : ∀ a, ι a) (e : ∀ a, cd (v a) = 0) : PolynomialRingsNs280 Γ v := ⟨fun _ => 0, .const 0, e⟩
theorem linear_recurrence_eq_of_computable_lem (hL : Δ.L = Γ.L) (h : PolynomialRingsNs1076 Γ P) {g : ℕ → ℕ} (hg : Primrec g) :
    ∃ R, PolynomialRingsNs1076 Δ R ∧ ∀ a b, g (Δ.enc b) = Γ.enc a → Δ.arr b = Γ.arr a → (P a ↔ R b) := by
  obtain ⟨P', h1, h2⟩ := h
  refine ⟨fun b => P' (g (Δ.enc b)) (Δ.arr b), ⟨fun k t => P' (g k) t, ?_, fun _ => Iff.rfl⟩, fun a b e1 e2 => by simp only [h2, e1, e2]⟩
  rw [hL]
  exact Γ.L.core_arithmetic_eq_lem_22754 P' g (fun _ n => n) h1 hg Primrec₂.right
theorem core_arithmetic_eq_lem_16074 (t u : ℕ → ℂ) (n : ℕ) : coreArithmeticDef_1216 t u (2 * n) = t n := by simp [coreArithmeticDef_1216]
theorem core_arithmetic_eq_zero_lem_388 (t u : ℕ → ℂ) (n : ℕ) : coreArithmeticDef_1216 t u (2 * n + 1) = u n := by
  have : (2 * n + 1) / 2 = n := by omega
  simp [coreArithmeticDef_1216, this]
theorem core_arithmetic_eq_zero_lem_780 (z : Unit → ℂ) : Function.extend cd z 0 0 = z () := (inj (T := Unit)).extend_apply z 0 ()
theorem tot_deg_le_lem_164 (z : Unit → ℂ) : Function.extend cd z 0 1 = 0 := Function.extend_apply' _ _ _ fun ⟨_, h⟩ => Nat.zero_ne_one h

namespace K
variable (k : K)
include k
theorem mid (Γ : CoreArithmeticNs2664) : ArtinGaloisNs82 Γ Γ id := (k.mor Γ fun _ => Unit).1
theorem IsMatrixLinearLePred76 (Γ : CoreArithmeticNs2664) (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)] : ArtinGaloisNs82 Γ (Γ.primeDef_258 ι) Sigma.fst := (k.mor Γ ι).2.1
theorem matrix_linear_eq_lem_120 (Γ : CoreArithmeticNs2664) (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)] : ArtinGaloisNs82 Γ (Γ.polynomialRingsDef_562 ι) Sigma.fst := (k.mor Γ ι).2.2.1
theorem core_arithmetic_le_lem_90 (Γ : CoreArithmeticNs2664) : ArtinGaloisNs82 Γ (U Γ) Sigma.fst := k.matrix_linear_eq_lem_120 Γ _
theorem core_arithmetic_eq_lem_10620 (Γ : CoreArithmeticNs2664) (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)] : PolynomialRingsNs280 (Γ.primeDef_258 ι) fun z => z.2 := (k.mor Γ ι).2.2.2.1
theorem core_arithmetic_eq_lem_9548 (Γ : CoreArithmeticNs2664) (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)] : IsPolynomialRingsEqPred490 (Γ.polynomialRingsDef_562 ι) fun z => z.2 := (k.mor Γ ι).2.2.2.2.1
theorem polynomial_rings_eq_of_matrix_lem_166 (h : ArtinGaloisNs82 Γ Δ σ) {τ : Θ.α → Δ.α} (h' : ArtinGaloisNs82 Δ Θ τ) : ArtinGaloisNs82 Γ Θ fun c => σ (τ c) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).1 Θ τ h'
theorem witt_subspace_eq_lem_6 (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)] (h : ArtinGaloisNs82 Γ Δ σ) {v : ∀ b, ι (σ b)} (core_arithmetic_eq_lem_15176 : PolynomialRingsNs280 Δ v) : ArtinGaloisNs82 (Γ.primeDef_258 ι) Δ fun b => ⟨σ b, v b⟩ :=
  ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.1 v core_arithmetic_eq_lem_15176
theorem artin_galois_le_lem_818 (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)] (h : ArtinGaloisNs82 Γ Δ σ) : ArtinGaloisNs82 (Γ.polynomialRingsDef_562 ι) (Δ.polynomialRingsDef_562 fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩ :=
  ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.1
theorem polynomial_rings_eq_lem_4466 (h : ArtinGaloisNs82 Γ Δ σ) (hP : PolynomialRingsNs1076 Γ P) : PolynomialRingsNs1076 Δ fun b => P (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.1 P hP
theorem polynomial_rings_eq_lem_48 (h : ArtinGaloisNs82 Γ Δ σ) (hF : WittSubspaceNs282 Γ F) : WittSubspaceNs282 Δ fun b => F (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.2.1 F hF
theorem polynomial_rings_eq_lem_72 (h : ArtinGaloisNs82 Γ Δ σ) (t : SchemesCurvesNs588 Γ ι) : SchemesCurvesNs588 Δ fun b => ι (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.1 t
theorem matrix_det_sum_eq_lem (h : ArtinGaloisNs82 Γ Δ σ) {v : ∀ a, ι a} (core_arithmetic_eq_lem_15176 : PolynomialRingsNs280 Γ v) : PolynomialRingsNs280 Δ fun b => v (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.1 v core_arithmetic_eq_lem_15176
theorem core_arithmetic_eq_lem_9530 (h : ArtinGaloisNs82 Γ Δ σ) (μ : Δ.α → Type) [∀ a, InjTypeclass (μ a)] : ArtinGaloisNs82 Γ (Δ.primeDef_258 μ) fun z => σ z.1 := (k.polynomial_rings_eq_of_matrix_lem_166 h (k.IsMatrixLinearLePred76 Δ μ) :)
theorem IsMvpolyPolyLtPred22 (h : ArtinGaloisNs82 Γ Δ σ) (μ : Δ.α → Type) [∀ a, InjTypeclass (μ a)] : ArtinGaloisNs82 Γ (Δ.polynomialRingsDef_562 μ) fun z => σ z.1 := (k.polynomial_rings_eq_of_matrix_lem_166 h (k.matrix_linear_eq_lem_120 Δ μ) :)
theorem core_arithmetic_eq_lem_4396 {X : (Γ.primeDef_258 ι).α → ℂ} (hx : WittSubspaceNs282 (Γ.primeDef_258 ι) X) (h : ArtinGaloisNs82 Γ Δ σ) {v : ∀ b, ι (σ b)} (core_arithmetic_eq_lem_15176 : PolynomialRingsNs280 Δ v) : WittSubspaceNs282 Δ fun b => X ⟨σ b, v b⟩ :=
  (k.polynomial_rings_eq_lem_48 (k.witt_subspace_eq_lem_6 ι h core_arithmetic_eq_lem_15176) hx :)
theorem polynomial_rings_eq_lem_7108 {X : (Γ.primeDef_258 ι).α → ℂ} (hx : WittSubspaceNs282 (Γ.primeDef_258 ι) X) (h : ArtinGaloisNs82 Γ Δ σ) : WittSubspaceNs282 (Δ.primeDef_258 fun b => ι (σ b)) fun z => X ⟨σ z.1, z.2⟩ :=
  (k.core_arithmetic_eq_lem_4396 hx (k.core_arithmetic_eq_lem_9530 h fun b => ι (σ b)) (k.core_arithmetic_eq_lem_10620 Δ fun b => ι (σ b)) :)
theorem core_arithmetic_eq_lem_174 (h : PolynomialRingsNs1076 Γ P) : PolynomialRingsNs1076 Γ fun a => ¬ P a := (k.core_arithmetic_eq_lem_18562.1 Γ P P h).1
theorem core_arithmetic_eq_lem_264 (h : PolynomialRingsNs1076 Γ P) (h' : PolynomialRingsNs1076 Γ Q) : PolynomialRingsNs1076 Γ fun a => P a ∧ Q a := (k.core_arithmetic_eq_lem_18562.1 Γ P Q h).2 h'
theorem core_arithmetic_eq_lem_240 (h : PolynomialRingsNs1076 Γ P) (h' : PolynomialRingsNs1076 Γ Q) : PolynomialRingsNs1076 Γ fun a => P a → Q a := polynomial_rings_eq_lem_78 (k.core_arithmetic_eq_lem_174 (k.core_arithmetic_eq_lem_264 h (k.core_arithmetic_eq_lem_174 h'))) fun _ => by tauto
theorem core_arithmetic_eq_lem_20328 {R : Γ.α → Prop} (h : PolynomialRingsNs1076 Γ P) (h' : PolynomialRingsNs1076 Γ Q) (h'' : PolynomialRingsNs1076 Γ R) : PolynomialRingsNs1076 Γ fun a => (P a → Q a) ∧ (¬ P a → R a) :=
  (k.core_arithmetic_eq_lem_264 (k.core_arithmetic_eq_lem_240 h h') (k.core_arithmetic_eq_lem_240 (k.core_arithmetic_eq_lem_174 h) h'') :)
theorem card_abs_prod_le_lem (h : CoreArithmeticInjNs2 Γ P) : PolynomialRingsNs1076 Γ P := k.core_arithmetic_eq_lem_18562.2.1 Γ P h
theorem core_arithmetic_eq_lem_19620 (Γ : CoreArithmeticNs2664) : SchemesCurvesNs588 Γ fun _ => Unit := (k.core_arithmetic_eq_lem_18274 Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem matrix_linear_eq_zero_of_norm_lem_2 {n : Γ.α → ℕ} (hn : PolynomialRingsNs1072 Γ n) : SchemesCurvesNs588 Γ fun a => Fin (n a) := (k.core_arithmetic_eq_lem_18274 Γ (fun _ => Unit) (fun _ => Unit) n).2.1 hn
theorem submoduleDef_184 (t : SchemesCurvesNs588 Γ ι) (t' : SchemesCurvesNs588 Γ κ) : SchemesCurvesNs588 Γ fun a => ι a × κ a := (((k.core_arithmetic_eq_lem_18274 Γ ι κ fun _ => 0).2.2.1 t).2.2 t').1
theorem mvpoly_poly_eq_lem_28 {v : ∀ a, ι a} {w : ∀ a, κ a} (core_arithmetic_eq_lem_15176 : PolynomialRingsNs280 Γ v) (hw : PolynomialRingsNs280 Γ w) : PolynomialRingsNs280 Γ fun a => (v a, w a) :=
  ((k.core_arithmetic_eq_lem_18274 Γ ι κ fun _ => 0).2.2.2.2.1 fun a => (v a, w a)).2 ⟨core_arithmetic_eq_lem_15176, hw⟩
theorem core_arithmetic_eq_lem_20708 {v : ∀ a, ι a × κ a} (core_arithmetic_eq_lem_15176 : PolynomialRingsNs280 Γ v) : (PolynomialRingsNs280 Γ fun a => (v a).1) ∧ PolynomialRingsNs280 Γ fun a => (v a).2 := ((k.core_arithmetic_eq_lem_18274 Γ ι κ fun _ => 0).2.2.2.2.1 v).1 core_arithmetic_eq_lem_15176
theorem tot_deg_eq_of_mvpoly_poly_lem_16 {v w : ∀ a, ι a} (core_arithmetic_eq_lem_15176 : PolynomialRingsNs280 Γ v) (hw : PolynomialRingsNs280 Γ w) : PolynomialRingsNs1076 Γ fun a => v a = w a :=
  k.card_abs_prod_le_lem (((k.core_arithmetic_eq_lem_18274 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 v core_arithmetic_eq_lem_15176).2.2.2.1 w hw)
section
variable [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι)
include t
theorem polynomial_rings_exists_lem_342 {R : (Γ.primeDef_258 ι).α → Prop} (h : PolynomialRingsNs1076 (Γ.primeDef_258 ι) R) : PolynomialRingsNs1076 Γ fun a => ∀ i, R ⟨a, i⟩ := (k.core_arithmetic_eq_lem_18562.2.2 Γ ι t).1 (fun a i => R ⟨a, i⟩) h
theorem sum_eq_lem_680 {R : (Γ.polynomialRingsDef_562 ι).α → Prop} (h : PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 ι) R) : PolynomialRingsNs1076 Γ fun a => ∀ x, R ⟨a, x⟩ := ((k.core_arithmetic_eq_lem_18562.2.2 Γ ι t).2 (fun a x => R ⟨a, x⟩) h).1
theorem core_arithmetic_prop_lem_12 {R : (Γ.polynomialRingsDef_562 ι).α → Prop} (h : PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 ι) R) {X : (Γ.primeDef_258 ι).α → ℂ} (hx : WittSubspaceNs282 (Γ.primeDef_258 ι) X) : PolynomialRingsNs1076 Γ fun a => R ⟨a, fun i => X ⟨a, i⟩⟩ :=
  ((k.core_arithmetic_eq_lem_18562.2.2 Γ ι t).2 (fun a x => R ⟨a, x⟩) h).2 (fun a i => X ⟨a, i⟩) hx
end
theorem finrank_det_le_of_submodule_matrix_lem {R : (U Γ).α → Prop} (h : PolynomialRingsNs1076 (U Γ) R) (hF : WittSubspaceNs282 Γ F) : PolynomialRingsNs1076 Γ fun a => R ⟨a, fun _ => F a⟩ :=
  (k.core_arithmetic_prop_lem_12 (k.core_arithmetic_eq_lem_19620 Γ) h (k.polynomial_rings_eq_lem_48 (k.IsMatrixLinearLePred76 Γ fun _ => Unit) hF) :)
theorem polynomialRingsDef_42 (Γ : CoreArithmeticNs2664) : WittSubspaceNs282 (U Γ) fun z => z.2 () :=
  (k.core_arithmetic_eq_lem_4396 (k.core_arithmetic_eq_lem_9548 Γ fun _ => Unit) (k.mid (U Γ)) (convex_measure_eq_zero_lem_18 (Γ := U Γ) (ι := fun _ => Unit) (fun _ => ()) fun _ => rfl) :)
theorem core_arithmetic_eq_lem_20546 (h : WittSubspaceNs282 Γ F) : WittSubspaceNs282 (U Γ) fun z => F z.1 := (k.polynomial_rings_eq_lem_48 (k.core_arithmetic_le_lem_90 Γ) h :)
theorem eq (hF : WittSubspaceNs282 Γ F) (hG : WittSubspaceNs282 Γ G) : PolynomialRingsNs1076 Γ fun a => F a = G a := (k.finrank_det_le_of_submodule_matrix_lem (R := fun z => z.2 () = G z.1) hG hF :)
theorem core_arithmetic_eq_lem_21386 [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι) {E : (Γ.polynomialRingsDef_562 ι).α → ℂ} (hE : WittSubspaceNs282 (Γ.polynomialRingsDef_562 ι) E) {X : (Γ.primeDef_258 ι).α → ℂ} (hx : WittSubspaceNs282 (Γ.primeDef_258 ι) X) :
    WittSubspaceNs282 Γ fun a => E ⟨a, fun i => X ⟨a, i⟩⟩ :=
  (k.core_arithmetic_prop_lem_12 (k.polynomial_rings_eq_lem_72 (k.core_arithmetic_le_lem_90 Γ) t) (k.eq (k.polynomial_rings_eq_lem_48 (k.matrix_linear_eq_lem_120 (U Γ) fun z => ι z.1) (k.polynomialRingsDef_42 Γ)) (k.polynomial_rings_eq_lem_48 (k.artin_galois_le_lem_818 ι (k.core_arithmetic_le_lem_90 Γ)) hE)) (k.polynomial_rings_eq_lem_7108 hx (k.core_arithmetic_le_lem_90 Γ)) :)
theorem core_arithmetic_eq_lem_2602 (κ : Γ.α → Type) [∀ a, InjTypeclass (κ a)] [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι) {φ : ((Γ.polynomialRingsDef_562 ι).primeDef_258 fun z => κ z.1).α → ℂ}
    (hφ : WittSubspaceNs282 ((Γ.polynomialRingsDef_562 ι).primeDef_258 fun z => κ z.1) φ) (h : ArtinGaloisNs82 Γ Δ σ) {Y : (Δ.primeDef_258 fun b => ι (σ b)).α → ℂ} (hY : WittSubspaceNs282 (Δ.primeDef_258 fun b => ι (σ b)) Y)
    {i : ∀ b, κ (σ b)} (hi : PolynomialRingsNs280 Δ i) : WittSubspaceNs282 Δ fun b => φ ⟨⟨σ b, fun l => Y ⟨b, l⟩⟩, i b⟩ :=
  (k.core_arithmetic_eq_lem_21386 (k.polynomial_rings_eq_lem_72 h t) (k.core_arithmetic_eq_lem_4396 hφ (k.artin_galois_le_lem_818 ι h) (k.matrix_det_sum_eq_lem (k.matrix_linear_eq_lem_120 Δ fun b => ι (σ b)) hi)) hY :)
end K
end PolynomialRingsNs1080.CoreArithmeticNs3764
