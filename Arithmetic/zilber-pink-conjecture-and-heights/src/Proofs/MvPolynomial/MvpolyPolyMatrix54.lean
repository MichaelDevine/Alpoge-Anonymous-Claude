import Proofs.Scheme.SchemeIntermediateFieldNumberField5
import Proofs.Scheme.SchemeMvpolyPoly

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671
open Matrix Complex MvPolynomial
open aux_sym_9078 (aux_sym_5591 AuxNs1460 mvpolyComplexDistDef_12 aux_sym_6188 ex)
open AuxStruct54

def aux_sym_5088 {n : ℕ} (γ : aux_sym_5527 n) : aux_sym_5046 n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
def aux_sym_13 {n : ℕ} (U : aux_sym_5898 n) : Submodule ℂ (aux_sym_3583 n ℂ) := Submodule.span ℂ ((fun x => aux_sym_135 (aux_sym_8218 x)) '' (U : Set (aux_sym_3583 n ℚ)))
def aux_sym_4062 {n n' : ℕ} (α : Matrix (Fin n') (Fin n) ℚ) : Matrix (Fin n') (Fin n) ℝ := α.map (Rat.cast : ℚ → ℝ)
namespace AuxStruct54
variable (D : AuxStruct54)
def aux_sym_5619 (U : aux_sym_5898 D.n) : aux_sym_5898 D.n := ⨅ x ∈ U, LinearMap.ker (ad D.L ℚ x).mulVecLin
def aux_sym_1508 (U : aux_sym_5898 D.n) : aux_sym_5898 D.n := Submodule.span ℚ {z | ∃ x ∈ U, ∃ x' ∈ U, z = ad D.L ℚ x *ᵥ x'}
def slice (U : aux_sym_5898 D.n) (y : aux_sym_3583 D.n ℝ) : Submodule ℂ (aux_sym_3583 D.n ℂ) := aux_sym_13 U ⊓ LinearMap.range (D.pm y).mulVecLin
def AuxNs244 (U : aux_sym_5898 D.n) (N : ℕ) (v : aux_sym_5046 D.n ℤ) : Prop := 0 < N ∧ ∀ a, aux_sym_7755 (v *ᵥ a) ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • aux_sym_7755 a - aux_sym_7755 (v *ᵥ a)) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0
def aux_sym_3590 (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ D.aux_sym_1508 (D.aux_decl_364 y) = ⊥
def aux_sym_6206 (S K : Set (aux_sym_3583 D.n ℝ)) : Set (Set (aux_sym_3583 D.n ℝ)) :=
  {Y | (∃ γ, auxDef_4889 D.L D.y₀ γ ∧ Y = aux_sym_47 γ '' S) ∧ (Y ∩ K).Nonempty}
def AuxStruct27 (S : Set (aux_sym_3583 D.n ℝ)) (x : aux_sym_3583 D.n ℝ) : Prop := x ∈ S ∧ ∀ γ ∈ D.aux_sym_5807 3, aux_sym_47 γ x ∈ S → aux_sym_47 γ '' S = S
def auxDef_5201 (B : Set (aux_sym_3583 D.n ℝ)) : Prop :=
  ∀ f f', D.aux_sym_8435 f → D.aux_sym_8435 f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0
def AuxNs407 (B : Set (aux_sym_3583 D.n ℝ)) (U : aux_sym_5898 D.n) : Prop := ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → aux_sym_5527 D.n),
  (∀ i, γ i ∈ D.aux_sym_5807 3 ∧ ∀ y ∈ B, aux_sym_47 (γ i) y ∈ B) ∧ ad D.L ℚ x = ∑ i, c i • (aux_sym_5088 (γ i) - 1)
variable {D} (C : D.AuxNs171)
def AuxNs171.aux_sym_2561 (σ : ℂ ≃+* ℂ) (u : ℕ → aux_sym_5046 D.n ℤ) (N : ℕ) (x x' : aux_sym_3583 D.n ℝ) : Prop := ∃ v, C.AuxNs1714 σ x x' v ∧ aux_sym_2711 N (v N) (u N)
def AuxNs171.auxDef_10551 (σ : ℂ ≃+* ℂ) (u : ℕ → aux_sym_5046 D.n ℤ) (B S : Set (aux_sym_3583 D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, C.aux_sym_2561 σ u N x x'
end AuxStruct54
namespace F
def aux_sym_3085 : Prop := ∀ (D : AuxStruct54) (M : ℕ), (∀ γ, γ ∈ D.aux_sym_5807 M ↔ auxDef_4889 D.L D.y₀ γ ∧ aux_sym_2711 M γ.1 1) ∧
  ∀ γ, auxDef_4889 D.L D.y₀ γ → D.AuxNs199 D (aux_sym_5088 γ)
def aux_sym_3740 : Prop := ∀ (D : AuxStruct54) U y, D.aux_sym_5787 U y → (∃ N, D.AuxNs313 U N) ∧ (∀ N, D.AuxNs313 U N ↔ ∃ v, D.AuxNs244 U N v) ∧
  (∃ a ∈ aux_sym_4713 U, y - a ∈ aux_sym_4713 (D.aux_sym_5619 U)) ∧ D.aux_sym_5787 (D.aux_sym_5619 U) y ∧ D.aux_sym_7570 (D.aux_decl_364 y) y ∧
  (∀ x ∈ D.X, x ∈ D.aux_sym_179 U y ↔ D.co y x ∈ D.slice U y) ∧ Module.finrank ℂ (D.slice U y) = D.aux_sym_5355 U y ∧ D.auxDef_5201 (D.aux_sym_179 U y) ∧
  ∀ N v, D.AuxNs244 U N v → ∀ x ∈ D.X, D.AuxNs5301 (v.map (Int.cast : ℤ → ℂ)) x ↔ D.aux_sym_5787 U x
def aux_sym_10759 : Prop := ∀ (D : AuxStruct54) U y, D.aux_sym_5787 U y → (∀ x ∈ D.aux_sym_179 U y, D.aux_sym_5787 U x ∧ D.aux_sym_5355 U x = D.aux_sym_5355 U y) ∧
  (∀ U', D.aux_sym_5787 U' y → D.aux_sym_179 U y ⊆ D.aux_sym_179 U' y → D.aux_sym_5355 U y ≤ D.aux_sym_5355 U' y ∧ (D.aux_sym_5355 U' y ≤ D.aux_sym_5355 U y → D.aux_sym_179 U y = D.aux_sym_179 U' y)) ∧
  ∀ (O : Set (aux_sym_3583 D.n ℝ)) (𝒳 : Set (Set (aux_sym_3583 D.n ℝ))), IsOpen O → y ∈ O → 𝒳.Finite →
    (∀ S ∈ 𝒳, ∃ U' y', D.aux_sym_5787 U' y' ∧ S = D.aux_sym_179 U' y') → O ∩ D.aux_sym_179 U y ⊆ ⋃₀ 𝒳 → ∃ S ∈ 𝒳, D.aux_sym_179 U y ⊆ S
def AuxNs5713 : Prop := ∀ (D : AuxStruct54) U y, (D.aux_sym_5787 U y → ∃ U₀ ≤ U, D.AuxNs458 U₀ y ∧ D.aux_sym_179 U₀ y = D.aux_sym_179 U y) ∧
  (D.AuxNs458 U y → (∀ x ∈ D.aux_sym_179 U y, D.AuxNs458 U x) ∧ D.aux_sym_1508 U = U ∧
    ∀ U' y', D.aux_sym_5787 U' y' → D.aux_sym_179 U y ⊆ D.aux_sym_179 U' y' → U ≤ U')
def AuxNs5361 : Prop := ∀ (D : AuxStruct54) U y, (D.aux_sym_7570 U y → (∀ x, x ∈ D.aux_sym_179 U y → D.aux_sym_7570 U x) ∧ D.sd y ≤ D.aux_sym_5355 U y ∧
    ∀ x, D.aux_sym_5787 U x → D.aux_sym_5355 U x = D.aux_sym_5355 U y → x ∈ D.aux_sym_179 U y) ∧
  (D.aux_sym_5787 U y → D.aux_sym_7570 (U ⊔ D.aux_decl_364 y) y ∧
    D.aux_sym_5355 (U ⊔ D.aux_decl_364 y) y + Module.finrank ℂ ↥(D.slice U y ⊓ D.slice (D.aux_decl_364 y) y) = D.sd y + D.aux_sym_5355 U y)
def aux_sym_11004 : Prop := ∀ (D D' : AuxStruct54) α U y, D.AuxNs199 D' α → D.aux_sym_5787 U y → D'.aux_sym_5787 (U.map α.mulVecLin) (aux_sym_4062 α *ᵥ y) ∧
  (aux_sym_4062 α).mulVec '' D.aux_sym_179 U y = D'.aux_sym_179 (U.map α.mulVecLin) (aux_sym_4062 α *ᵥ y) ∧
  D'.aux_sym_5355 (U.map α.mulVecLin) (aux_sym_4062 α *ᵥ y) = D.aux_sym_5355 U y ∧ D'.aux_decl_364 (aux_sym_4062 α *ᵥ y) = (D.aux_decl_364 y).map α.mulVecLin ∧
  (D.AuxNs458 U y → D'.AuxNs458 (U.map α.mulVecLin) (aux_sym_4062 α *ᵥ y))
def auxDef_6035 : Prop := ∀ D : AuxStruct54, {y | D.aux_sym_3590 y}.Countable ∧ (∀ y ∈ D.X, D.aux_sym_3590 y ↔ D.sd y = 0) ∧
  ∀ U y, D.aux_sym_7570 U y → y ∈ closure {x ∈ D.aux_sym_179 U y | D.aux_sym_3590 x}
def auxDef_4529 : Prop := ∀ (D : AuxStruct54) P (c : ℝ) N, 0 < c → {U | D.AuxNs313 U N ∧ ∃ y, D.aux_sym_22 P c y ∧ D.aux_sym_5787 U y}.Finite
def auxDef_3095 : Prop := ∀ (D : AuxStruct54) P (c : ℝ) U y, 0 < c → D.aux_sym_5787 U y → (D.aux_sym_6206 (D.aux_sym_179 U y) {x | D.aux_sym_22 P c x}).Finite
def compactDef_3 : Prop := ∀ (D : AuxStruct54) U y, D.aux_sym_5787 U y → (∀ K ⊆ D.X, IsCompact K → (D.aux_sym_6206 (D.aux_sym_179 U y) K).Finite) ∧
  ∀ M U' y', D.aux_sym_5787 U' y' → D.aux_sym_179 U' y' ⊆ aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y) → ∃ γ ∈ D.aux_sym_5807 M, D.aux_sym_179 U' y' ⊆ aux_sym_47 γ '' D.aux_sym_179 U y
def auxDef_1449 : Prop := ∀ (D : AuxStruct54) U y (O : Set (aux_sym_3583 D.n ℝ)), D.aux_sym_5787 U y → IsOpen O → (O ∩ D.aux_sym_179 U y).Nonempty →
  ∃ x ∈ O, D.AuxStruct27 (D.aux_sym_179 U y) x
def AuxNs195 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ y y' u, C.AuxNs1714 σ y y' u → ∀ γ ∈ D.aux_sym_5807 3, ∀ y'' u'',
  C.AuxNs1714 σ (aux_sym_47 γ y) y'' u'' → ∃ β ∈ D.aux_sym_5807 3, y'' = aux_sym_47 β y' ∧ ∀ N, 0 < N → aux_sym_2711 N (u'' N * γ.1) (β.1 * u N)
def AuxNs335 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ y y' u M, C.AuxNs1714 σ y y' u → 0 < M → 3 ∣ M →
  aux_sym_9078.F.AuxNs504 D.X (aux_sym_9078.F.aux_sym_4243 (C.θ M)) (C.aux_sym_2561 σ u M)
def aux_sym_2246 : Prop := ∀ (D : AuxStruct54) U y, ∀ β ∈ D.aux_sym_5807 3, D.AuxNs458 U y → aux_sym_47 β '' D.aux_sym_179 U y = D.aux_sym_179 U y →
  U.map (aux_sym_5088 β).mulVecLin = U ∧ ∀ z ∈ D.aux_sym_5619 U, aux_sym_5088 β *ᵥ z = z
def aux_sym_6164 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ y y' u U U', C.AuxNs1714 σ y y' u → AuxNs339 u U U' →
  Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧ (∀ h_step_3945, AuxNs339 u U h_step_3945 → AuxNs339 u U (U' ⊓ h_step_3945)) ∧
  AuxNs339 u (D.aux_sym_1508 U) (D.aux_sym_1508 U') ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → AuxNs339 u (D.aux_sym_5619 U) (D.aux_sym_5619 U'))
def aux_sym_8862 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ x' x u U y B, C.AuxNs1714 σ x' x u → D.aux_sym_5787 U y → x' ∈ B → B ⊆ D.X → D.auxDef_5201 B →
  (∀ b ∈ B, ∃ z ∈ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y), C.aux_sym_2561 σ u 3 b z) →
    ∃ γ ∈ D.aux_sym_5807 3, x ∈ aux_sym_47 γ '' D.aux_sym_179 U y ∧ C.auxDef_10551 σ u B (aux_sym_47 γ '' D.aux_sym_179 U y)
def aux_sym_11020 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ x' x u U U' B, C.AuxNs1714 σ x' x u → D.AuxNs458 U x → D.AuxStruct27 (D.aux_sym_179 U x) x →
  x' ∈ B → C.auxDef_10551 σ u B (D.aux_sym_179 U x) → D.AuxNs458 U' x' → D.AuxNs407 B U' → AuxNs339 u U' U
def aux_sym_9258 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ y y' u U, C.AuxNs1714 σ y y' u → D.AuxNs458 U y → ∃ U', D.AuxNs458 U' y' ∧
  AuxNs339 u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.aux_sym_5355 U' y' = D.aux_sym_5355 U y ∧ C.auxDef_10551 σ u (D.aux_sym_179 U y) (D.aux_sym_179 U' y')
def auxDef_9360 : Prop := ∀ (D D' : AuxStruct54), ∃ (E : AuxStruct54) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
  (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
    reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
  (∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ ∀ (C : D.AuxNs171) (C' : D'.AuxNs171), ∃ P : E.AuxNs171,
    ∀ σ x y u x' y' u', C.AuxNs1714 σ x y u → C'.AuxNs1714 σ x' y' u' → P.AuxNs1714 σ (Sum.elim x x' ∘ e.symm)
      (Sum.elim y y' ∘ e.symm) fun N => reindex e e (fromBlocks (u N) 0 0 (u' N))
def aux_sym_7685 : Prop := ∀ (D D' : AuxStruct54) (C : D.AuxNs171) (C' : D'.AuxNs171) σ α y y' y'' u u'', D.AuxNs199 D' α → C.AuxNs1714 σ y y' u →
  C'.AuxNs1714 σ (aux_sym_4062 α *ᵥ y) y'' u'' → ∃ β, D.AuxNs199 D' β ∧ aux_sym_5838 u u'' α β ∧ y'' = aux_sym_4062 β *ᵥ y'
def auxDef_7869 : Prop := ∀ (D : AuxStruct54) y, D.aux_sym_3590 y → ∃ α, D.AuxNs199 D α ∧ aux_sym_4062 α *ᵥ y = y ∧
  (∀ x, α *ᵥ x = x ↔ x ∈ D.aux_sym_5619 (D.aux_decl_364 y)) ∧ ∃ P : Polynomial ℂ, D.aux_sym_905 y = Polynomial.aeval (α.map (Rat.cast : ℚ → ℂ)) P
def auxDef_12293 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ α β y y' u, D.AuxNs199 D α → D.AuxNs199 D β → aux_sym_4062 α *ᵥ y = y → aux_sym_4062 β *ᵥ y' = y' →
  C.AuxNs1714 σ y y' u → aux_sym_5838 u u α β →
    (α.map (Rat.cast : ℚ → ℂ) * D.aux_sym_68 y).charpoly.map (σ : ℂ →+* ℂ) = (β.map (Rat.cast : ℚ → ℂ) * D.aux_sym_68 y').charpoly
def AuxNs4347 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ y y' u, C.AuxNs1714 σ y y' u → D.aux_sym_3590 y → D.aux_sym_3590 y' ∧ AuxNs339 u (D.aux_decl_364 y) (D.aux_decl_364 y')
def auxDef_11804 : Prop := ∀ g, ∃ (D : AuxStruct54) (C : D.AuxNs171) (ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] aux_sym_9078.AuxNs196 g ℚ) (π : aux_sym_9078.aux_sym_3628 g → aux_sym_3583 D.n ℝ),
  (∀ A, aux_sym_9078.aux_sym_2941 A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = aux_sym_7755 b) ↔ ∃ B, ρ a = aux_sym_9078.aux_sym_345 B) ∧
  (∀ τ ∈ aux_sym_9078.aux_sym_5808 g, Real D ⊤ ρ (π τ) τ) ∧ ∀ σ τ τ' v, aux_sym_9078.AuxNs1714 σ τ τ' v → aux_sym_9078.AuxNs1940 3 (v 3) 1 →
    ∃ u, C.AuxNs1714 σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, aux_sym_9078.aux_sym_345 A = ρ (aux_sym_7755 a) → aux_sym_9078.aux_sym_345 B = ρ (aux_sym_7755 (u N *ᵥ a)) →
      aux_sym_9078.AuxNs1940 N (v N * A) (B * v N)
def auxDef_4846 : Prop := auxDef_13075 fun D M _ _ θ => M = 3 → (∀ S, D.aux_sym_1043 S ↔ ∃ U y, D.aux_sym_7570 U y ∧ S = aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | D.aux_sym_1043 S ∧ p ∈ S} (D.aux_sym_3023 p) ∧ aux_sym_9078.F.dim D.X (aux_sym_9078.F.aux_sym_4243 θ) (D.aux_sym_3023 p) = D.sd p ∧
    ∀ N, D.auxDef_2384 (D.aux_sym_3023 p) N ↔ ∃ U, D.aux_sym_7570 U p ∧ D.aux_sym_5355 U p = D.sd p ∧ D.AuxNs313 U N
def AuxNs475 : Prop := ∀ (D : AuxStruct54) U U' N v (y : ℂ → aux_sym_3583 D.n ℝ) (w : ℂ → aux_sym_5046 D.n ℂ), D.AuxNs4853 y → aux_sym_9078.aux_sym_8435 (aux_sym_6188 w) → mvpolyComplexDistDef_12 1 (aux_sym_6188 w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → D.AuxNs244 U N v → D.aux_sym_7570 U (y 0) → D.aux_sym_5787 U' (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.aux_sym_179 U' (y 0) ∧ D.AuxNs5301 (w t) (y t)) →
    mvpolyComplexDistDef_12 (1 + Module.finrank ℂ ↥(D.slice U' (y 0) ⊓ D.slice U (y 0))) fun t => D.co D.y₀ (y t)
def aux_sym_1183 : Prop := auxDef_13075 fun D M _ _ θ => M = 3 → ∀ V U N v (y : ℂ → aux_sym_3583 D.n ℝ) (w : ℂ → aux_sym_5046 D.n ℂ),
  aux_sym_9078.F.aux_sym_223 D.X (aux_sym_9078.F.aux_sym_4243 θ) V → D.AuxNs4853 y → aux_sym_9078.aux_sym_8435 (aux_sym_6188 w) → mvpolyComplexDistDef_12 1 (aux_sym_6188 w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.AuxNs244 U N v → D.aux_sym_7570 U (y 0) → D.aux_sym_5355 U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.AuxNs5301 (w t) (y t)) → aux_sym_9078.F.AuxNs156 D.X θ D.aux_sym_3023 V (y 0)
end F

end aux_sym_6671
