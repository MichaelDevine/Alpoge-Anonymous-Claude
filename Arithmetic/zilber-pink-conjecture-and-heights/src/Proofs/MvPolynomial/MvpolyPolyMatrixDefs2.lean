import Proofs.MvPolynomial.MvpolyMatrixLinIndep4
import Proofs.MvPolynomial.MvpolyPolyMatrix84
import Proofs.Convex.ConvexMvpolyMatrixDefs
import Proofs.MvPolynomial.MvpolyMatrixFinrank8
import Proofs.IntermediateField.IntermediateFieldMatrixTrace2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243 aux_sym_4418)
open aux_sym_6671.aux_sym_298 (AuxStruct68)

structure AuxNs3698 (D : AuxStruct54) where
  AuxNs1714 : D.aux_sym_7954
  wf : ∀ σ y y' u, AuxNs1714 σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ aux_sym_2711 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → aux_sym_2711 N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      aux_sym_2711 N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  one : ∀ y ∈ D.X, ∀ y' u, AuxNs1714 (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.aux_sym_5807 3, y' = aux_sym_47 γ y ∧ ∀ N, 0 < N → aux_sym_2711 N (u N) γ.1
  inv : ∀ σ y y' u, AuxNs1714 σ y y' u → ∃ u', AuxNs1714 σ.symm y' y u' ∧ ∀ N, 0 < N → aux_sym_2711 N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', AuxNs1714 σ y y' u → AuxNs1714 σ' y' y'' u' → AuxNs1714 (σ.trans σ') y y'' fun N => u' N * u N
  tot : ∀ M σ y y' u, 0 < M → 3 ∣ M → AuxNs1714 σ y y' u → ∀ x ∈ D.X, ∃ x' v, AuxNs1714 σ x x' v ∧ aux_sym_2711 M (v M) (u M)
section
variable {D D' E : AuxStruct54} {n n' : ℕ}
def auxDef_13783 (C : D.AuxNs171) : AuxNs3698 D := ⟨C.AuxNs1714, C.wf, C.one, C.inv, C.mul, fun M σ y y' u a b h x hx =>
  ((C.lin M σ y y' u a b h).choose_spec.2 x hx).1⟩
def AuxNs3698.aux_sym_2561 (T : AuxNs3698 D) (σ : ℂ ≃+* ℂ) (u : ℕ → aux_sym_5046 D.n ℤ) (N : ℕ) (x x' : aux_sym_3583 D.n ℝ) : Prop :=
  ∃ v, T.AuxNs1714 σ x x' v ∧ aux_sym_2711 N (v N) (u N)
def AuxNs3698.auxDef_10551 (T : AuxNs3698 D) (σ : ℂ ≃+* ℂ) (u : ℕ → aux_sym_5046 D.n ℤ) (B S : Set (aux_sym_3583 D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, T.aux_sym_2561 σ u N x x'
def aux_sym_995 (D : AuxStruct54) (M : ℕ) (W : Set (aux_sym_3583 D.n ℝ)) : Prop := aux_sym_9078.F.aux_sym_223 D.X D.aux_sym_4913 W ∧ aux_sym_1032 (D.aux_sym_5807 M) W = W
def AuxNs1361 (T : AuxNs3698 D) : Prop := ∀ M σ y y' u, 0 < M → 3 ∣ M → T.AuxNs1714 σ y y' u → ∀ W, aux_sym_995 D M W → aux_sym_995 D M (aux_sym_4418 (T.aux_sym_2561 σ u M) W)
structure aux_sym_7879 (D : AuxStruct54) (u u' : ℕ → aux_sym_5046 D.n ℤ) : Prop where
  aux_sym_6375 : ∀ N N', 0 < N' → N ∣ N' → aux_sym_2711 N (u N) (u N') ∧ aux_sym_2711 N (u' N) (u' N')
  aux_sym_1028 : ∀ N, 0 < N → ∀ a, aux_sym_2711 N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
    aux_sym_2711 N (u' N * ad D.L ℤ a) (ad D.L ℤ (u' N *ᵥ a) * u' N)
  inv : ∀ N, 0 < N → aux_sym_2711 N (u' N * u N) 1 ∧ aux_sym_2711 N (u N * u' N) 1
def aux_sym_6097 (u : ℕ → aux_sym_5046 n ℤ) (a a' : aux_sym_3583 n ℚ) : Prop := ∃ (d : ℕ) (A A' : aux_sym_3583 n ℤ), 0 < d ∧ aux_sym_7755 A = (d : ℚ) • a ∧
  aux_sym_7755 A' = (d : ℚ) • a' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i
def matrixDef_261 (u : ℕ → aux_sym_5046 n ℤ) (u₁ : ℕ → aux_sym_5046 n' ℤ) (U : aux_sym_5898 n) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N : ℕ, 0 < N → ∀ a, aux_sym_7755 a ∈ U → ∀ i, (N : ℤ) ∣ ((u₁ N * A - B * u N) *ᵥ a) i
def aux_decl_12 (D : AuxStruct54) {R : Type} [CommRing R] (a b : aux_sym_3583 D.n R) : R := a ⬝ᵥ aux_sym_9261 D.L R *ᵥ b
def aux_sym_8701 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (a : aux_sym_3583 D.n ℚ) : Prop := ad D.L ℝ y *ᵥ aux_sym_8218 a = 0
def aux_sym_10518 (D D' : AuxStruct54) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
def aux_sym_3505 (D D' : AuxStruct54) (U : aux_sym_5898 D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : aux_sym_3583 D.n ℝ) (y₁ : aux_sym_3583 D'.n ℝ) : Prop :=
  D.AuxNs458 U y ∧ y₁ ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
    ad D'.L ℝ y₁ *ᵥ aux_sym_8218 (α *ᵥ x) = aux_sym_4062 α *ᵥ (ad D.L ℝ y *ᵥ aux_sym_8218 x)
variable (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
def aux_sym_297 {R : Type} (x : aux_sym_3583 D.n R) (x' : aux_sym_3583 D'.n R) : aux_sym_3583 E.n R := Sum.elim x x' ∘ e.symm
def aux_sym_3452 {R : Type} [Zero R] (A : aux_sym_5046 D.n R) (B : aux_sym_5046 D'.n R) : aux_sym_5046 E.n R := reindex e e (fromBlocks A 0 0 B)
def auxDef_688 : Prop := (∀ (R : Type) [CommRing R] x x', ad E.L R (aux_sym_297 e x x') = aux_sym_3452 e (ad D.L R x) (ad D'.L R x')) ∧
  (∀ x x', aux_sym_297 e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ E.y₀ = aux_sym_297 e D.y₀ D'.y₀
def AuxNs6722 (T : AuxNs3698 D) (T' : AuxNs3698 D') (P : AuxNs3698 E) : Prop := ∀ σ z z' w, P.AuxNs1714 σ z z' w ↔ ∃ x y u x' y' u',
  T.AuxNs1714 σ x y u ∧ T'.AuxNs1714 σ x' y' u' ∧ z = aux_sym_297 e x x' ∧ z' = aux_sym_297 e y y' ∧ ∀ N, 0 < N → aux_sym_2711 N (w N) (aux_sym_3452 e (u N) (u' N))
def aux_sym_2838 {κ κ' : Type} (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (θ' : aux_sym_3583 D'.n ℝ → κ' → ℂ) (z : aux_sym_3583 E.n ℝ) (p : κ × κ') : ℂ :=
  θ (fun i => z (e (.inl i))) p.1 * θ' (fun i => z (e (.inr i))) p.2
def AuxStruct114 (U : aux_sym_5898 D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (G : aux_sym_5898 E.n) : Prop := ∀ z, z ∈ G ↔ ∃ x ∈ U, z = aux_sym_297 e x (α *ᵥ x)
def Pair (T : AuxNs3698 D) (T' : AuxNs3698 D') : Prop :=
  ∃ (E : AuxStruct54) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) (P : AuxNs3698 E), auxDef_688 e ∧ AuxNs6722 e T T' P ∧ AuxNs1361 P
end

def aux_sym_10335 : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 3 • y) → ∀ x, ρ x = x
def K : Prop := ∀ (D : AuxStruct54) u u', aux_sym_7879 D u u' → ∀ U U', AuxNs339 u U U' → Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
  (∀ V V', AuxNs339 u V V' → AuxNs339 u (U ⊓ V) (U' ⊓ V') ∧ AuxNs339 u (U ⊔ V) (U' ⊔ V')) ∧ AuxNs339 u (D.aux_sym_1508 U) (D.aux_sym_1508 U') ∧
  AuxNs339 u' (D.aux_sym_5619 U') (D.aux_sym_5619 U) ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → AuxNs339 u' U' U ∧
    ∀ N v N', D.AuxNs244 U N v → D.AuxNs313 U' N' → ∃ v', D.AuxNs244 U' N v' ∧ ∀ M, 0 < M → aux_sym_2711 M (u M * v) (v' * u M))
def aux_sym_7836 : Prop := ∀ (D : AuxStruct54) u u', aux_sym_7879 D u u' → (∀ a a', aux_sym_6097 u a a' → aux_sym_6097 u' a' a ∧ (∀ c : ℚ, aux_sym_6097 u (c • a) (c • a')) ∧
    (∀ b b', aux_sym_6097 u b b' → aux_sym_6097 u (a + b) (a' + b') ∧ aux_sym_6097 u (ad D.L ℚ a *ᵥ b) (ad D.L ℚ a' *ᵥ b') ∧ aux_decl_12 D a b = aux_decl_12 D a' b' ∧
      (a = b → a' = b')) ∧ (∀ U U', AuxNs339 u U U' → a ∈ U → a' ∈ U') ∧ aux_sym_5838 u u (ad D.L ℚ a) (ad D.L ℚ a') ∧
    ∀ A, a = aux_sym_7755 A → ∃ A', a' = aux_sym_7755 A' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i) ∧
  (∀ U U' : aux_sym_5898 D.n, (∀ a ∈ U, ∃ a' ∈ U', aux_sym_6097 u a a') → AuxNs339 u U U') ∧
  (∀ a B, aux_sym_5838 u u (ad D.L ℚ a) B → ∃ a', aux_sym_6097 u a a' ∧ B = ad D.L ℚ a') ∧
  ∀ α β (Q : Polynomial ℚ), aux_sym_5838 u u α β → aux_sym_5838 u u (Polynomial.aeval α Q) (Polynomial.aeval β Q)
def auxDef_13884 : Prop := ∀ (D D' : AuxStruct54) u u' v v' α, aux_sym_7879 D u u' → aux_sym_7879 D' v v' →
  (∀ β, aux_sym_5838 u v α β → β.rank = α.rank ∧ (aux_sym_10518 D D' α → aux_sym_10518 D D' β)) ∧ ∀ U U' β, matrixDef_261 u v U α β → AuxNs339 u U U' →
    (AuxNs339 u' U' U → AuxNs339 v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧ AuxNs339 v' (U'.map β.mulVecLin) (U.map α.mulVecLin)) ∧
    ∀ V, IsCompl U V → IsCompl U' V → (∀ a ∈ V, aux_sym_6097 u a a ∧ ∃ b, aux_sym_6097 v (α *ᵥ a) b) →
      ∃ β₁, aux_sym_5838 u v α β₁ ∧ ∀ a ∈ U', β₁ *ᵥ a = β *ᵥ a
def aux_sym_67 : Prop := ∀ (D : AuxStruct54) (T : AuxNs3698 D) σ y y' u, T.AuxNs1714 σ y y' u → (∃ u', aux_sym_7879 D u u' ∧ T.AuxNs1714 σ.symm y' y u' ∧
    ∀ N, 0 < N → ∀ x x', T.aux_sym_2561 σ u N x x' ↔ T.aux_sym_2561 σ.symm u' N x' x) ∧
  (∀ γ ∈ D.aux_sym_5807 3, ∀ y'' u'', T.AuxNs1714 σ (aux_sym_47 γ y) y'' u'' → ∃ β ∈ D.aux_sym_5807 3, y'' = aux_sym_47 β y' ∧
    ∀ N, 0 < N → aux_sym_2711 N (u'' N * γ.1) (β.1 * u N)) ∧
  (∀ γ ∈ D.aux_sym_5807 3, T.AuxNs1714 σ y (aux_sym_47 γ y') (fun N => γ.1 * u N) ∧ T.AuxNs1714 σ (aux_sym_47 γ y) y' fun N => u N * γ⁻¹.1) ∧
  ∀ M x x', 0 < M → 3 ∣ M → T.aux_sym_2561 σ u M x x' → (∀ N, N ∣ M → T.aux_sym_2561 σ u N x x') ∧
    ∀ z z', T.aux_sym_2561 σ u M z z' → (z ∈ aux_sym_1032 (D.aux_sym_5807 M) {x} ↔ z' ∈ aux_sym_1032 (D.aux_sym_5807 M) {x'})

def auxDef_10878 : Prop := auxDef_13075 fun D M _ _ θ => ∀ (T : AuxNs3698 D) σ y y' u, AuxNs1361 T → T.AuxNs1714 σ y y' u → ∀ W, aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) W →
  aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) (aux_sym_4418 (T.aux_sym_2561 σ u M) W) ∧ (∀ x x', T.aux_sym_2561 σ u M x x' → (x ∈ W ↔ x' ∈ aux_sym_4418 (T.aux_sym_2561 σ u M) W)) ∧
    (aux_sym_9078.F.auxDef_14139 D.X (aux_sym_4243 θ) W → aux_sym_9078.F.auxDef_14139 D.X (aux_sym_4243 θ) (aux_sym_4418 (T.aux_sym_2561 σ u M) W)) ∧
    aux_sym_9078.F.aux_decl_20 D.X (aux_sym_4243 θ) (aux_sym_4418 (T.aux_sym_2561 σ u M) W) = aux_sym_9078.F.aux_decl_20 D.X (aux_sym_4243 θ) W
def AuxNs335 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171), AuxNs1361 (auxDef_13783 C)
def aux_sym_8862 : Prop := ∀ (D : AuxStruct54) (T : AuxNs3698 D) σ x' x u U y B, AuxNs1361 T → T.AuxNs1714 σ x' x u → D.aux_sym_5787 U y → x' ∈ B → B ⊆ D.X → D.auxDef_5201 B →
  (∀ b ∈ B, ∃ z ∈ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y), T.aux_sym_2561 σ u 3 b z) →
    ∃ γ ∈ D.aux_sym_5807 3, x ∈ aux_sym_47 γ '' D.aux_sym_179 U y ∧ T.auxDef_10551 σ u B (aux_sym_47 γ '' D.aux_sym_179 U y)
def aux_sym_11020 : Prop := ∀ (D : AuxStruct54) (T : AuxNs3698 D) σ x' x u U U' B, T.AuxNs1714 σ x' x u → D.AuxNs458 U x → D.AuxStruct27 (D.aux_sym_179 U x) x →
  x' ∈ B → T.auxDef_10551 σ u B (D.aux_sym_179 U x) → D.AuxNs458 U' x' → D.AuxNs407 B U' → AuxNs339 u U' U
def aux_sym_10324 : Prop := ∀ (D : AuxStruct54) (T : AuxNs3698 D) σ y' y u₀ U y₀, AuxNs1361 T → T.AuxNs1714 σ y' y u₀ → D.AuxNs458 U y₀ → ∃ U' x' x u,
  D.AuxNs458 U' x' ∧ D.AuxStruct27 (D.aux_sym_179 U y₀) x ∧ T.AuxNs1714 σ x' x u ∧ AuxNs339 u U' U ∧
    aux_sym_4418 (flip (T.aux_sym_2561 σ u₀ 3)) (aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y₀)) ⊆ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U' x')
def aux_sym_9258 : Prop := ∀ (D : AuxStruct54) (T : AuxNs3698 D) σ y y' u U, AuxNs1361 T → T.AuxNs1714 σ y y' u → D.AuxNs458 U y → ∃ U', D.AuxNs458 U' y' ∧
  AuxNs339 u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.aux_sym_5355 U' y' = D.aux_sym_5355 U y ∧
    ∀ x ∈ D.aux_sym_179 U y, ∃ x' ∈ D.aux_sym_179 U' y', ∃ v, T.AuxNs1714 σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.aux_sym_5807 3,
      aux_sym_47 γ '' D.aux_sym_179 U' y' = D.aux_sym_179 U' y' ∧ aux_sym_2711 N (v N) (γ.1 * u N)

def AuxNs217 : Prop := ∀ D D' : AuxStruct54, ∃ (E : AuxStruct54) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n), auxDef_688 e
def auxDef_5044 (P : ∀ D D' E : AuxStruct54, (Fin D.n ⊕ Fin D'.n ≃ Fin E.n) → Prop) : Prop := ∀ D D' E e, auxDef_688 e → P D D' E e
def aux_sym_7822 : Prop := auxDef_5044 fun D D' E e => (∀ M γ, 3 ∣ M → (γ ∈ E.aux_sym_5807 M ↔ ∃ a ∈ D.aux_sym_5807 M, ∃ b ∈ D'.aux_sym_5807 M, γ.1 = aux_sym_3452 e a.1 b.1)) ∧
  (∀ (a : aux_sym_5527 D.n) (b : aux_sym_5527 D'.n), ∃ γ : aux_sym_5527 E.n, γ.1 = aux_sym_3452 e a.1 b.1) ∧ ∀ x ∈ D.X, ∀ x' ∈ D'.X,
    E.co E.y₀ (aux_sym_297 e x x') = aux_sym_297 e (D.co D.y₀ x) (D'.co D'.y₀ x') ∧ ∀ g g', E.aux_sym_9256 (aux_sym_3452 e g g') (aux_sym_297 e x x') = D.aux_sym_9256 g x * D'.aux_sym_9256 g' x'
def aux_sym_5904 : Prop := auxDef_5044 fun D D' E e => ∀ (T : AuxNs3698 D) (T' : AuxNs3698 D'), ∃ P : AuxNs3698 E, AuxNs6722 e T T' P
def auxDef_3615 : Prop := auxDef_5044 fun D D' E e => ∀ (M : ℕ) (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) 𝒯
  (θ' : aux_sym_3583 D'.n ℝ → κ' → ℂ) h_step_53088, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → D'.Base M θ' h_step_53088 → ∀ W, aux_sym_995 E M W ↔ aux_sym_9078.F.aux_sym_223 E.X (aux_sym_4243 (aux_sym_2838 e θ θ')) W
def aux_sym_5976 : Prop := ∀ (D D' : AuxStruct54) (C : D.AuxNs171) (C' : D'.AuxNs171), Pair (auxDef_13783 C) (auxDef_13783 C')
def normExpDef_9 : Prop := ∀ (D : AuxStruct54) U y, D.aux_sym_5787 U y → ∀ x, x ∈ D.aux_sym_179 U y ↔ ∃ Y ∈ aux_sym_4713 U, x = NormedSpace.exp (ad D.L ℝ Y) *ᵥ y
def auxDef_3783 : Prop := ∀ (D D' : AuxStruct54) U α y y₁, aux_sym_3505 D D' U α y y₁ → ∀ x ∈ D.aux_sym_179 U y, y₁ + aux_sym_4062 α *ᵥ (x - y) ∈ D'.X
def auxDef_9101 : Prop := auxDef_5044 fun D D' E e => (∀ U α, ∃ G, AuxStruct114 e U α G) ∧
  (∀ G : aux_sym_5898 E.n, (∀ x', aux_sym_297 e 0 x' ∈ G → x' = 0) → ∃ U α, AuxStruct114 e U α G) ∧ ∀ U α G, AuxStruct114 e U α G →
    Module.finrank ℚ G = Module.finrank ℚ U ∧ (∀ x x', aux_sym_297 e x x' ∈ aux_sym_4713 G ↔ x ∈ aux_sym_4713 U ∧ x' = aux_sym_4062 α *ᵥ x) ∧
    ∀ y y₁, E.AuxNs458 G (aux_sym_297 e y y₁) ↔ aux_sym_3505 D D' U α y y₁
def finrankDef_25 : Prop := ∀ (D D' : AuxStruct54) (T : AuxNs3698 D) (T' : AuxNs3698 D') σ U α y y' u y₁ h_step_11537 v, Pair T T' → aux_sym_3505 D D' U α y y₁ →
  T.AuxNs1714 σ y y' u → T'.AuxNs1714 σ y₁ h_step_11537 v → ∃ U' β, aux_sym_3505 D D' U' β y' h_step_11537 ∧ AuxNs339 u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ matrixDef_261 u v U α β ∧ ∀ N, 0 < N → ∀ x ∈ D.aux_sym_179 U y, ∃ x' ∈ D.aux_sym_179 U' y',
      T.aux_sym_2561 σ u N x x' ∧ T'.aux_sym_2561 σ v N (y₁ + aux_sym_4062 α *ᵥ (x - y)) (h_step_11537 + aux_sym_4062 β *ᵥ (x' - y'))
def auxDef_11408 : Prop := ∀ D : AuxStruct54, (∃ U, IsCompl U (D.aux_sym_5619 U) ∧ (∀ a, a ∈ D.aux_sym_5619 U ↔ ∀ x ∈ D.X, aux_sym_8701 D x a) ∧
    ∀ y ∈ D.X, D.AuxNs458 U y ∧ y ∈ aux_sym_4713 U ∧ ∀ V, D.AuxNs458 V y → V ≤ U) ∧ ∀ y ∈ D.X, (∀ a, a ∈ D.aux_sym_5619 (D.aux_decl_364 y) ↔ aux_sym_8701 D y a) ∧
  (∀ z, ad D.L ℝ y *ᵥ z = 0 → 0 ≤ aux_decl_12 D z z → z = 0) ∧ ∀ U, D.aux_sym_1508 U = U → ∀ a ∈ aux_sym_4713 U, ∀ z ∈ aux_sym_4713 (D.aux_sym_5619 U), aux_decl_12 D a z = 0
def auxDef_4475 : Prop := ∀ (D D' : AuxStruct54) β, D.AuxNs199 D' β → (aux_sym_4062 β).mulVec '' D.X = D'.X ∧ ∀ M, 0 < M → ∃ M', 0 < M' ∧ M ∣ M' ∧
  ∀ γ ∈ D.aux_sym_5807 M', ∃ γ' ∈ D'.aux_sym_5807 M, aux_sym_5088 γ' * β = β * aux_sym_5088 γ
def AuxNs2909 {D D' : AuxStruct54} (T : AuxNs3698 D) (T' : AuxNs3698 D') (σ : ℂ ≃+* ℂ) (u : ℕ → aux_sym_5046 D.n ℤ) (v : ℕ → aux_sym_5046 D'.n ℤ)
    (α β : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  ∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ x x', T.aux_sym_2561 σ u M' x x' → T'.aux_sym_2561 σ v M (aux_sym_4062 α *ᵥ x) (aux_sym_4062 β *ᵥ x')
def aux_sym_7685 : Prop := ∀ (D D' : AuxStruct54) (T : AuxNs3698 D) (T' : AuxNs3698 D') σ α y y' y'' u v, Pair T T' → D.AuxNs199 D' α → T.AuxNs1714 σ y y' u →
  T'.AuxNs1714 σ (aux_sym_4062 α *ᵥ y) y'' v → ∃ β, D.AuxNs199 D' β ∧ aux_sym_5838 u v α β ∧ y'' = aux_sym_4062 β *ᵥ y' ∧ AuxNs2909 T T' σ u v α β

def auxDef_7909 : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ P : Polynomial ℚ, Set.InjOn (Polynomial.aeval · P) (f.rootSet ℂ) ∧
  ∀ a ∈ f.rootSet ℂ, Polynomial.aeval a P ≠ 0 ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
    Polynomial.aeval (a + b) P = Polynomial.aeval a P * Polynomial.aeval b P
def auxDef_7869 : Prop := ∀ (D : AuxStruct54), ∀ y ∈ D.X, ∀ a, aux_sym_8701 D y a → ∃ (α : aux_sym_5046 D.n ℚ) (Q : Polynomial ℚ), D.AuxNs199 D α ∧ aux_sym_4062 α *ᵥ y = y ∧
  Q.eval 1 = 0 ∧ ad D.L ℚ a = Polynomial.aeval α Q
def auxDef_6274 : Prop := ∀ (D : AuxStruct54) (T : AuxNs3698 D) σ y y' u a, Pair T T → T.AuxNs1714 σ y y' u → aux_sym_8701 D y a → ∃ a', aux_sym_8701 D y' a' ∧ aux_sym_6097 u a a'
def aux_decl_357 {D : AuxStruct54} (c : AuxStruct68 D) (f : Fin (c.N + 1) → aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) : ℂ := (Matrix.of fun i => Fin.cons (f i y)
  fun p => fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def auxDef_628 : Prop := auxDef_13075 fun D _ κ _ θ => ∀ c : AuxStruct68 D, ∀ y ∈ D.X, c.N = D.aux_sym_5355 ⊤ y ∧
  ∃ I : Fin (c.N + 1) → κ, aux_decl_357 c (fun i x => θ x (I i)) y ≠ 0
def complexDef_375 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) (c : AuxStruct68 D) σ y y' u (M w : ℕ) (ι : Type) (F F' : ι → aux_sym_3583 D.n ℝ → ℂ), 0 < M →
  3 ∣ M → C.AuxNs1714 σ y y' u → (∀ i, D.AuxStruct153 M w (F i) ∧ D.AuxStruct153 M w (F' i)) →
  (∀ x x', C.aux_sym_2561 σ u M x x' → aux_sym_5591 (fun i => σ (F i x)) fun i => F' i x') → ∀ I J : Fin (c.N + 1) → ι,
    σ (aux_decl_357 c (F ∘ I) y) * aux_decl_357 c (F' ∘ J) y' = σ (aux_decl_357 c (F ∘ J) y) * aux_decl_357 c (F' ∘ I) y'
def SL : Prop := ∀ (D : AuxStruct54) α, D.AuxNs199 D α → (∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ k f, D.AuxStruct153 M k f →
    D.AuxStruct153 M' k fun x => f (aux_sym_4062 α *ᵥ x) / D.aux_sym_9256 (α.map (Rat.cast : ℚ → ℂ)) x ^ k) ∧ ∀ c : AuxStruct68 D, ∀ y ∈ D.X,
  D.aux_sym_9256 (α.map (Rat.cast : ℚ → ℂ)) y ≠ 0 ∧ AnalyticAt ℂ (fun v => c.cd (aux_sym_4062 α *ᵥ c.pt v)) (c.cd y) ∧ (aux_sym_4062 α *ᵥ y = y →
    ∑ p, fderiv ℂ (fun v => c.cd (aux_sym_4062 α *ᵥ c.pt v)) (c.cd y) (Pi.single p 1) p = (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace)
def auxDef_12293 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ α β y y' u, D.AuxNs199 D α → D.AuxNs199 D β → aux_sym_4062 α *ᵥ y = y → aux_sym_4062 β *ᵥ y' = y' →
  C.AuxNs1714 σ y y' u → AuxNs2909 (auxDef_13783 C) (auxDef_13783 C) σ u u α β →
    σ (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace = (β.map (Rat.cast : ℚ → ℂ) * D.pm y').trace
def auxDef_3463 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ y y' u a a', C.AuxNs1714 σ y y' u → aux_sym_8701 D y a → aux_sym_6097 u a a' →
  σ (I * (aux_decl_12 D y (aux_sym_8218 a) : ℝ)) = I * (aux_decl_12 D y' (aux_sym_8218 a') : ℝ)
def auxDef_4290 : Prop := aux_sym_67 → K → aux_sym_7836 → auxDef_11408 → aux_sym_5976 → auxDef_6274 → auxDef_3463 → F.AuxNs4347
def auxDef_12731 : Prop := F.aux_sym_3740 → F.aux_sym_10759 → F.AuxNs5713 → F.AuxNs5361 → F.auxDef_6035 → F.aux_sym_2246 → aux_sym_67 → K → AuxNs335 → aux_sym_9258 → F.AuxNs4347 → finrankDef_51
def auxDef_2365 : Prop := F.AuxNs5713 → aux_sym_67 → K → aux_sym_7836 → auxDef_13884 → auxDef_11408 → auxDef_3783 → aux_sym_5976 → finrankDef_25 → auxDef_6274 → auxDef_3463 → auxDef_5492
def auxDef_6843 : Prop := aux_sym_10335 → aux_sym_67 → aux_sym_7836 → auxDef_11408 → aux_sym_5976 → auxDef_6274 → auxDef_10135
def auxDef_10222 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ y u U, C.AuxNs1714 σ y y u → D.AuxNs458 U y → AuxNs339 u U U
def auxDef_306 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ y y' u, C.AuxNs1714 σ y y' u → ∀ z : aux_sym_5046 D.n ℤ,
  (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → ∀ N, 0 < N → aux_sym_2711 N (u N * z) (z * u N)
def auxDef_14132 : Prop := aux_sym_9078.F.ringHomSubfieldComplexDef_3 → aux_sym_9078.F.aux_sym_5953 → F.aux_sym_3085 → F.AuxNs5361 → F.aux_sym_11004 → F.auxDef_6035 → F.auxDef_4529 → F.auxDef_4846 → AuxStruct23.complexContinuousNormDef_2 → auxDef_12687 → auxDef_9491 → finrankDef_51 → auxDef_10148
def auxDef_5371 : Prop := auxDef_5044 fun D D' E e => ∀ (C : D.AuxNs171) (C' : D'.AuxNs171) M U α G y y₁, 0 < M → 3 ∣ M → aux_sym_3505 D D' U α y y₁ →
  AuxStruct114 e U α G → aux_sym_9078.F.auxDef_14139 E.X (aux_sym_4243 (aux_sym_2838 e (C.θ M) (C'.θ M))) (aux_sym_1032 (E.aux_sym_5807 M) (E.aux_sym_179 G (aux_sym_297 e y y₁))) ∧ (D.aux_sym_3590 y → D'.aux_sym_3590 y₁ →
    aux_sym_9078.F.mvpolyComplexCoeffDef_7 (aux_sym_2838 e (C.θ M) (C'.θ M)) aux_sym_9078.F.aux_sym_4014 (aux_sym_1032 (E.aux_sym_5807 M) (E.aux_sym_179 G (aux_sym_297 e y y₁))))

def AuxNs4273 {n : ℕ} (U : aux_sym_5898 n) (X : ℕ) : Prop := U ≤ Submodule.span ℚ {x ∈ U | ∃ a, x = aux_sym_7755 a ∧ ∀ i, |a i| ≤ X}
def aux_sym_6519 (D : AuxStruct54) (U V : aux_sym_5898 D.n) : aux_sym_5898 D.n := ⨅ x ∈ U, V.comap (ad D.L ℚ x).mulVecLin
def AuxNs2409 (D : AuxStruct54) (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (y : aux_sym_3583 D.n ℝ) : Prop := aux_sym_7755 t ∈ U ∧ ∀ a ∈ U, ad D.L ℚ a *ᵥ aux_sym_7755 t = 0 → aux_sym_8701 D y a
def normDef_19 : Prop := ∀ D : AuxStruct54, ∃ t : aux_sym_3583 D.n ℤ, ∀ x ∈ D.X, ‖x‖ ≤ -aux_decl_12 D (aux_sym_8218 (aux_sym_7755 t)) x
def AuxNs475 : Prop := ∀ (D : AuxStruct54) t U y N v, (∀ x ∈ D.X, ‖x‖ ≤ -aux_decl_12 D (aux_sym_8218 (aux_sym_7755 t)) x) → D.aux_sym_5787 U y → D.AuxNs244 U N v →
  ∃ y₁ ∈ D.aux_sym_179 U y, AuxNs2409 D U (v *ᵥ t) y₁
def aux_sym_5618 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ U X, AuxNs4273 U X → (∀ y, D.aux_sym_5787 U y → ∃ N ≤ (X + 2) ^ c, D.AuxNs313 U N) ∧
  ∀ V, AuxNs4273 V X → AuxNs4273 (U ⊓ V) ((X + 2) ^ c) ∧ AuxNs4273 (aux_sym_6519 D U V) ((X + 2) ^ c)
def aux_sym_2288 : Prop := ∀ (D : AuxStruct54) P P' (c : ℝ), 0 < c → ∃ C : ℝ, ∀ x x' (A B : aux_sym_5046 D.n ℤ) (ν : ℝ), D.aux_sym_22 P c x → D.aux_sym_22 P' c x' →
  (aux_sym_9078.matrixDef_73 A)ᵀ * D.aux_sym_6532 x' = D.aux_sym_6532 x * aux_sym_9078.matrixDef_73 B → 0 < ν → (B * A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def aux_sym_1183 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ y u U t y₁, C.AuxNs1714 σ y y u → D.AuxNs458 U y → y₁ ∈ D.aux_sym_179 U y → AuxNs2409 D U t y₁ →
  ∃ t' x v, x ∈ D.aux_sym_179 U y ∧ C.AuxNs1714 σ y₁ x v ∧ AuxNs2409 D U t' x ∧ aux_decl_12 D t' t' = aux_decl_12 D t t
def aux_sym_6445 : Prop := ∀ (D : AuxStruct54) P P' (c : ℝ), 0 < c → ∃ k : ℕ, ∀ y U (X Y : ℕ), D.aux_sym_22 P c y → D.AuxNs458 U y → D.AuxNs313 U X →
  ∃ S : Finset (aux_sym_3583 D.n ℝ), S.card ≤ (X + Y + 2) ^ k ∧ ∀ t, ∀ x ∈ D.aux_sym_179 U y, ∀ γ ∈ D.aux_sym_5807 3, AuxNs2409 D U t x → |aux_decl_12 D t t| ≤ Y →
    D.aux_sym_22 P' c (aux_sym_47 γ x) → aux_sym_47 γ x ∈ S
def aux_sym_3388 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) k y, C.AuxStruct101 k y → (∀ γ ∈ D.aux_sym_5807 3, C.AuxStruct101 k (aux_sym_47 γ y)) ∧
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ u, C.AuxNs1714 σ y y u) ∧ ∀ x (S : Finset (aux_sym_3583 D.n ℝ)),
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ x' ∈ S, ∃ v, C.AuxNs1714 σ x x' v) →
      ∃ k₁, C.AuxStruct101 k₁ x ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * S.card
def AuxNs81 : Prop := ∀ D : AuxStruct54, (∀ U t y x, D.AuxNs458 U y → U ≤ D.aux_decl_364 y → U ≠ ⊥ → x ∈ D.aux_sym_179 U y → AuxNs2409 D U t x → D.aux_decl_364 x < D.aux_decl_364 y) ∧
  ∀ y ∈ D.X, (∃ N, D.AuxStruct232 y N) ∧ ∀ N, D.AuxStruct232 y N → (∀ γ ∈ D.aux_sym_5807 3, D.AuxStruct232 (aux_sym_47 γ y) N) ∧
    ∃ U, D.aux_sym_7570 U y ∧ D.aux_sym_5355 U y = D.sd y ∧ D.AuxNs313 U N
def aux_sym_9099 : Prop := ∀ D : AuxStruct54, ∃ k : ℕ, ∀ U y x X N₁, D.aux_sym_5787 U y → U ≤ D.aux_decl_364 y → x ∈ D.aux_sym_179 U y → D.AuxNs313 U X → D.AuxStruct232 x N₁ →
  ∃ N, D.AuxStruct232 y N ∧ N ≤ (X + N₁ + 2) ^ k
def auxDef_4158 : Prop := auxDef_12687 → auxDef_1901 → F.aux_sym_3085 → F.aux_sym_11004 → aux_sym_67 → normDef_19 → AuxNs475 → aux_sym_1183 → aux_sym_6445 → aux_sym_3388 → AuxNs81 → aux_sym_9099 → ∀ S, auxDef_13293 S
def auxDef_1120 : Prop := aux_sym_9078.aux_sym_7320.AuxNs1892 → F.auxDef_4846 → AuxNs81 → auxDef_3359

def linearMapSumDef_7 {g : ℕ} (D : AuxStruct54) (ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] aux_sym_9078.AuxNs196 g ℚ) (π : aux_sym_9078.aux_sym_3628 g → aux_sym_3583 D.n ℝ) : Prop := Function.Injective ρ ∧
  (∀ A, aux_sym_9078.aux_sym_2941 A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = aux_sym_7755 b) ↔ ∃ B, ρ a = aux_sym_9078.aux_sym_345 B) ∧
  (∀ x x', ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ Set.BijOn π (aux_sym_9078.aux_sym_5808 g) D.X ∧
  ∀ τ ∈ aux_sym_9078.aux_sym_5808 g, aux_sym_9078.aux_sym_822 τ = (2 : ℝ) • ∑ i, π τ i • aux_sym_9078.toR (ρ (Pi.single i 1))
def auxDef_2564 (P : ∀ (g : ℕ) (D : AuxStruct54), (aux_sym_3583 D.n ℚ →ₗ[ℚ] aux_sym_9078.AuxNs196 g ℚ) → (aux_sym_9078.aux_sym_3628 g → aux_sym_3583 D.n ℝ) → Prop) : Prop :=
  ∀ g D ρ π, linearMapSumDef_7 D ρ π → P g D ρ π
def linearMapDef_113 : Prop := ∀ g, ∃ (D : AuxStruct54) (ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] aux_sym_9078.AuxNs196 g ℚ), ∃ π, linearMapSumDef_7 D ρ π
def auxDef_6171 : Prop := auxDef_2564 fun g D ρ _ => ∀ γ, auxDef_4889 D.L D.y₀ γ → ∃ β : aux_sym_9078.aux_sym_5458 g, ∀ a, ρ (aux_sym_5088 γ *ᵥ a) * aux_sym_9078.aux_sym_345 β.1 = aux_sym_9078.aux_sym_345 β.1 * ρ a
def linearMapDef_109 {g : ℕ} {D : AuxStruct54} (ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] aux_sym_9078.AuxNs196 g ℚ) (π : aux_sym_9078.aux_sym_3628 g → aux_sym_3583 D.n ℝ) (T : AuxNs3698 D) : Prop := ∀ σ x x' u,
  T.AuxNs1714 σ x x' u ↔ aux_sym_2711 3 (u 3) 1 ∧ ∃ τ τ' v, ∃ β : aux_sym_9078.aux_sym_5458 g, aux_sym_9078.AuxNs1714 σ τ τ' v ∧ x = π τ ∧ x' = π (aux_sym_9078.aux_sym_47 β.1 τ') ∧
    ∀ N, 0 < N → ∀ a A B, aux_sym_9078.aux_sym_345 A = ρ (aux_sym_7755 a) → aux_sym_9078.aux_sym_345 B = ρ (aux_sym_7755 (u N *ᵥ a)) → aux_sym_9078.AuxNs1940 N (β.1 * v N * A) (B * (β.1 * v N))
def auxDef_5028 : Prop := auxDef_2564 fun _ D ρ π => ∃ T : AuxNs3698 D, linearMapDef_109 ρ π T ∧ ∀ σ τ τ' v, aux_sym_9078.AuxNs1714 σ τ τ' v → aux_sym_9078.AuxNs1940 3 (v 3) 1 →
  ∃ u, T.AuxNs1714 σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, aux_sym_9078.aux_sym_345 A = ρ (aux_sym_7755 a) → aux_sym_9078.aux_sym_345 B = ρ (aux_sym_7755 (u N *ᵥ a)) →
    aux_sym_9078.AuxNs1940 N (v N * A) (B * v N)
structure aux_sym_9159 (D : AuxStruct54) (M M' k : ℕ) {κ : Type} [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) : Prop where
  aux_sym_4243 : 0 < k ∧ 0 < M' ∧ 3 ∣ M ∧ M ∣ M' ∧ ∀ i, D.AuxStruct153 M' k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, aux_sym_5591 (θ y) (θ y') → y' ∈ aux_sym_1032 (D.aux_sym_5807 M) {y}
  aux_sym_8220 : ∀ y, D.AuxNs4853 y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  aux_sym_8427 : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ aux_sym_1032 (D.aux_sym_5807 M') K
def auxDef_2668 : Prop := ∀ (D : AuxStruct54) M M' k (κ : Type) [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ), aux_sym_9159 D M M' k θ →
  ∀ W, aux_sym_995 D M W → aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) W
def prodDef_3 : Prop := auxDef_5044 fun D D' E e => ∀ M M' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : aux_sym_3583 D.n ℝ → κ → ℂ)
  (θ' : aux_sym_3583 D'.n ℝ → κ' → ℂ), aux_sym_9159 D M M' k θ → aux_sym_9159 D' M M' k' θ' → aux_sym_9159 E M M' (k * k')
    (aux_sym_2838 e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def AuxNs1597 : Prop := auxDef_2564 fun _ D ρ π => ∀ T, linearMapDef_109 ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (M' k r : ℕ) (θ : aux_sym_3583 D.n ℝ → Fin r → ℂ),
  aux_sym_9159 D M M' k θ ∧ ∀ σ y y' u, T.AuxNs1714 σ y y' u → ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x x', T.aux_sym_2561 σ u M' x x' → aux_sym_5591 (fun i => σ (θ x i)) (A *ᵥ θ x')
def aux_sym_4958 : Prop := auxDef_2564 fun _ _ ρ π => ∀ T, linearMapDef_109 ρ π T → ∀ (D : AuxStruct54) (C : D.AuxNs171), Pair (auxDef_13783 C) T
def auxDef_6476 : Prop := aux_sym_67 → K → auxDef_13884 → finrankDef_25 → linearMapDef_113 → auxDef_5028 → aux_sym_4958 → auxDef_2904
end aux_sym_6671.aux_sym_2902
