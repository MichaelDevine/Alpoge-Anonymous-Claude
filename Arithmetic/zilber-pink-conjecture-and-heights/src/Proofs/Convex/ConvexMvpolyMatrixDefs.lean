import Proofs.MvPolynomial.MvpolyMatrixDetDefs3
import Proofs.Matrix.MatrixDetSubmodule10
import Proofs.Convex.ConvexIntermediateFieldMatrix
import Proofs.Convex.ConvexMvpolyMatrix7
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_298
open Matrix Complex Filter Topology Metric aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475
open aux_sym_6671.aux_sym_10665 (aux_sym_364)

structure MatrixComplexStruct (g : AuxStruct92) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : aux_sym_5458 g →* Matrix p p ℤ
  K : complexDef_360 g → Matrix p p ℝ
  H : complexDef_360 g → Matrix p p ℝ
  aux_sym_5420 : matrixDef_329 ℝ K g.X ∧ matrixDef_329 ℝ H g.X
  pos : ∀ v ∈ g.X, (H v).PosDef ∧ ∀ w, aux_sym_1133 ℝ H v w = H v * aux_sym_1133 ℝ K v (I • w)
  inv : ∀ γ, ∀ v ∈ g.X, (aux_sym_3459 (ρ γ))ᵀ * H (auxDef_2809 γ v) * aux_sym_3459 (ρ γ) = H v
  aux_sym_6938 : ∀ β, AnalyticOnNhd ℂ β AuxNs14 → Set.MapsTo β AuxNs14 g.X → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ AuxNs14, ∀ i j,
    |H (β u) i j| ≤ C * aux_sym_10288 u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * aux_sym_10288 u ^ c
structure AuxStruct68 (D : AuxStruct54) where
  N : ℕ
  B : Matrix (Fin D.n) (Fin N) ℂ
  Ω : Set (Fin N → ℂ)
  pt : (Fin N → ℂ) → aux_sym_3583 D.n ℝ
  cd : aux_sym_3583 D.n ℝ → Fin N → ℂ
  op : IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Function.Injective B.mulVec ∧ D.pm D.y₀ * B = B
  bij : (∀ v ∈ Ω, pt v ∈ D.X ∧ cd (pt v) = v) ∧ ∀ y ∈ D.X, cd y ∈ Ω ∧ pt (cd y) = y ∧ B *ᵥ cd y = D.co D.y₀ y
  aux_sym_5420 : AnalyticOnNhd ℝ pt Ω ∧ ContinuousOn cd D.X
  cr : ∀ v ∈ Ω, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w)
  aux_sym_5811 : ∀ γ, auxDef_4889 D.L D.y₀ γ → AnalyticOnNhd ℂ (fun v => cd (aux_sym_47 γ (pt v))) Ω
def AuxNs2921 {D : AuxStruct54} (c : AuxStruct68 D) (M : ℕ) (a : D.aux_sym_5807 M → (Fin c.N → ℂ) → Fin c.N → ℂ) (ρ : D.aux_sym_5807 M →* aux_sym_5046 D.n ℤ)
    (aux_sym_4952 aux_sym_2464 : aux_sym_5046 D.n (MvPolynomial (Fin c.N) ℂ)) : Prop := (∀ γ v, a γ v = c.cd (aux_sym_47 γ.1 (c.pt v)) ∧ ρ γ = γ.1.1) ∧
  ∀ v, aux_sym_4952.map (MvPolynomial.eval v) = D.e2 (c.B *ᵥ v) ∧ aux_sym_2464.map (MvPolynomial.eval v) = D.e2 (-(c.B *ᵥ v))
def auxDef_10322 (P : ∀ (D : AuxStruct54) (M : ℕ) (g : AuxStruct92), (complexDef_360 g → aux_sym_3583 D.n ℝ) → (aux_sym_5458 g → D.aux_sym_5807 M) → (aux_sym_5046 D.n ℂ → AuxNs196 g ℂ) → Prop) : Prop :=
  ∀ (D : AuxStruct54) (c : AuxStruct68 D) (M : ℕ) a ρ aux_sym_4952 aux_sym_2464 h₁ h₂, AuxNs2921 c M a ρ aux_sym_4952 aux_sym_2464 →
    P D M ⟨Fin c.N, Fin D.n, D.aux_sym_5807 M, c.Ω, a, ρ, aux_sym_4952, aux_sym_2464, D.aux_sym_68 D.y₀, c.op.1, h₁, h₂⟩ c.pt id id
structure aux_sym_87 (D : AuxStruct54) (B : Set (aux_sym_3583 D.n ℝ)) (Γ : Set (aux_sym_5527 D.n)) (U : aux_sym_5898 D.n) : Prop where
  aux_sym_10867 : ∀ y ∈ B, D.AuxNs458 U y ∧ B ⊆ D.aux_sym_179 U y
  span : ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → aux_sym_5527 D.n), (∀ i, γ i ∈ Γ) ∧ ∀ b : aux_sym_5046 D.n ℚ,
    ad D.L ℚ x * b - b * ad D.L ℚ x = ∑ i, c i • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b)

def auxDef_11976 : Prop := ∀ D : AuxStruct54, ∃ c : AuxStruct68 D, ∀ M, ∃ a ρ aux_sym_4952 aux_sym_2464, AuxNs2921 c M a ρ aux_sym_4952 aux_sym_2464 ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
  AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ aux_sym_2464 * aux_sym_4952 = 1 ∧ D.aux_sym_68 D.y₀ * D.aux_sym_68 D.y₀ = D.aux_sym_68 D.y₀
def auxDef_11145 : Prop := aux_sym_4540 → Lie.aux_sym_8163 → Lie.AuxNs2224 → auxDef_11976
def aux_sym_4376 : Prop := ∀ (g : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e)) Γ,
  MvpolySubgroupComplexStruct6 h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : MatrixComplexStruct g p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ ∈ Γ, ∀ b ∈ Λ, R.ρ γ *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ, (R.K q.2.1 - R.K q'.2.1) *ᵥ (fun i => (b i : ℝ)) ∈
      Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def auxDef_10667 : Prop := aux_sym_4540 → AuxNs249 → auxDef_14145 → mvpolySubgroupComplexDef_22 → aux_sym_10454 → aux_sym_4376
def mvpolyComplexFinsetDef_11 : Prop := ∀ (g : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e)) Γ,
  MvpolySubgroupComplexStruct6 h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : MatrixComplexStruct g p), ∀ q ∈ S, ∀ q' ∈ S,
    ∃ (s : Finset (aux_sym_5458 g)) (c : aux_sym_5458 g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b, (R.K q.2.1 - R.K q'.2.1) * b - b * (R.K q.2.1 - R.K q'.2.1) =
      ∑ γ ∈ s, c γ • (aux_sym_3459 (R.ρ γ) * b * aux_sym_3459 (R.ρ γ⁻¹) - b)
def auxDef_1393 : Prop := aux_sym_4540 → aux_sym_9513 → aux_sym_4376 → mvpolyComplexFinsetDef_11
def auxDef_6274 : Prop := auxDef_10322 fun D _ g pt π _ => ∃ R : MatrixComplexStruct g (Fin D.n), (∀ γ, R.ρ γ = (π γ).1.1) ∧ ∀ v, R.K v = (2 : ℝ) • ad D.L ℝ (pt v)
def auxDef_731 : Prop := aux_sym_10665.complexNormDef_28 → auxDef_6274
def auxDef_11167 : Prop := auxDef_10322 fun D _ g pt π _ => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) Γ, MvpolySubgroupComplexStruct6 h S Γ → IsConnected S → ∃ U, aux_sym_87 D ((fun p => pt p.2.1) '' S) ((fun γ => (π γ).1) '' Γ) U
def auxDef_3266 : Prop := aux_sym_10454 → mvpolyComplexFinsetDef_11 → auxDef_6274 → auxDef_11167
def auxDef_6280 : Prop := auxDef_10322 fun D _ g pt π ι => ∀ B (Γ : Subgroup (aux_sym_5458 g)) U 𝔥 (E : Submodule ℂ (AuxNs196 g ℂ)), ∀ v ∈ g.X, pt v ∈ B →
  aux_sym_87 D B ((fun γ => (π γ).1) '' Γ) U → matrixSubmoduleComplexDef_5 𝔥 → (∀ γ ∈ Γ, complexDef_221 𝔥 (auxDef_13176 ℂ γ)) → (∀ b ∈ 𝔥, ev v b ∈ E) → ι 1 = 1 →
    D.aux_sym_5355 U (pt v) ≤ Module.finrank ℂ E
def auxDef_879 : Prop := ∀ (D : AuxStruct54) U y t₀, D.AuxNs4853 y → t₀ ∈ ball (0 : ℂ) 1 → D.aux_sym_5787 U (y t₀) → (∀ᶠ t in 𝓝 t₀, y t ∈ D.aux_sym_179 U (y t₀)) →
  D.aux_sym_5787 U (y 0) ∧ D.aux_sym_5355 U (y 0) = D.aux_sym_5355 U (y t₀) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.aux_sym_179 U (y 0)
def auxDef_229 : Prop := ∀ (D : AuxStruct54) (c : AuxStruct68 D), ∃ 𝓗 : Subalgebra ℂ ((Fin c.N → ℂ) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ (fun y => F (c.cd y)) ∈ D.aux_sym_4913) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
    ∀ f, D.aux_sym_8435 f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω
def aux_decl_675 : Prop := complexDef_17 → Lie.aux_sym_8163 → aux_sym_10665.auxDef_10560 → auxDef_229
def complexDef_385 : Prop := ∀ (D : AuxStruct54) (c : AuxStruct68 D) (M k : ℕ) (f : Fin (c.N + 1) → aux_sym_3583 D.n ℝ → ℂ), (∀ i, D.AuxStruct153 M k (f i)) →
  D.AuxStruct153 M ((c.N + 1) * k + 1) fun y => (Matrix.of fun i => Fin.cons (f i y) fun p =>
    fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def auxDef_608 : Prop := N.aux_sym_8136 → N.auxDef_11238 → N.auxDef_13518 → F.aux_sym_3085 → aux_sym_10665.auxDef_10560 → auxDef_229 → complexDef_385
def aux_sym_9017 : Prop := auxDef_10322 fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ T ∈ 𝒯, ∀ 𝒰, T ⊆ 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : AuxNs2909 g (Option κ), U.Γ = ⊤ ∧ U.Ω = g.X ∩ pt ⁻¹' complexFinsetProdDef_5 D.X θ 𝒰 ∧
    (U.x = fun v => aux_sym_8103 θ c₀ 𝒰 (pt v)) ∧ AuxNs163 U ∧ IsPreconnected U.Ω ∧ (U.Ω.Nonempty → ∃ P, mvpolyIdealComplexDef_7 U P) ∧
    ∀ v ∈ U.Ω, ∃ f : aux_sym_6959 g → κ, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v)
def auxDef_9827 : Prop := convexComplexDef → mvpolyIdealComplexDef_47 → auxDef_229 → aux_sym_9017
def auxDef_11638 : Prop := ∀ (g : AuxStruct92) (m : Type) [Fintype m] (U : AuxNs2909 g m) P (f : aux_sym_6959 g → m), mvpolyIdealComplexDef_7 U P →
  ∀ j, AuxNs1017 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
def auxDef_13788 : Prop := mvpolyIdealSubgroupDef → auxDef_692 → auxDef_11638
def auxDef_13077 : Prop := auxDef_10322 fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) 𝒯 (U : AuxNs2909 g (Option κ)) P c₀
  (f : aux_sym_6959 g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 → mvpolyIdealComplexDef_7 U P →
    (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = aux_sym_9078.F.aux_sym_138 θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : AuxNs4271 U v1, C.f = fun p => some (f p)
def auxDef_6891 : Prop := aux_sym_4540 → aux_sym_9513 → aux_sym_3759 → N.aux_sym_8136 → N.auxDef_11238 → aux_sym_10665.complexDef_430 → auxDef_229 → complexDef_385 → auxDef_11638 → auxDef_13077
def auxDef_12013 : Prop := auxDef_11976 → aux_sym_5841 → complexDef_286 → complexDef_340 → auxDef_11668 → auxDef_11167 → auxDef_6280 → auxDef_879 → aux_sym_9017 → auxDef_13077 → aux_sym_5475
def auxDef_8082 : Prop := auxDef_11976 → auxDef_229 → mvpolyIdealComplexDef_47 → mvpolySubgroupComplexDef_6 → mvpolyIdealSubgroupDef → auxDef_11167 → aux_sym_9017 → aux_sym_122
def auxDef_3459 : Prop := F.aux_sym_3085 → aux_sym_10665.aux_sym_4958 → auxDef_4396

end aux_sym_6671.aux_sym_298
