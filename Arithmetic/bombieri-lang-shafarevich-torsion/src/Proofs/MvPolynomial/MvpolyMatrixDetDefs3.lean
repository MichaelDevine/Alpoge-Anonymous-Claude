import Proofs.MvPolynomial.MvpolyMatrixIdeal20
import Proofs.MvPolynomial.MvpolyMatrixTrace2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_298
open Matrix Complex Filter Topology Metric aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475

structure AuxStruct92 where
  κ : Type
  n : Type
  Γ : Type
  [h_step_49178 : Fintype κ]
  [h_step_21545 : DecidableEq κ]
  [fn : Fintype n]
  [aux_sym_9054 : DecidableEq n]
  [aux_sym_8744 : Group Γ]
  X : Set (κ → ℂ)
  a : Γ → (κ → ℂ) → κ → ℂ
  ρ : Γ →* Matrix n n ℤ
  aux_sym_4952 : Matrix n n (MvPolynomial κ ℂ)
  aux_sym_2464 : Matrix n n (MvPolynomial κ ℂ)
  E : Matrix n n ℂ
  op : IsOpen X
  law : ∀ v ∈ X, a 1 v = v ∧ ∀ γ, a γ v ∈ X ∧ AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : aux_sym_2464 * aux_sym_4952 = 1 ∧ E * E = E
attribute [instance] AuxStruct92.h_step_49178 AuxStruct92.h_step_21545 AuxStruct92.fn AuxStruct92.aux_sym_9054 AuxStruct92.aux_sym_8744
abbrev aux_sym_6959 (g : AuxStruct92) := g.κ
abbrev aux_sym_8611 (g : AuxStruct92) := g.n
abbrev aux_sym_5458 (g : AuxStruct92) := g.Γ
abbrev complexDef_360 (g : AuxStruct92) := aux_sym_6959 g → ℂ
abbrev AuxNs196 (g : AuxStruct92) (R : Type) := Matrix (aux_sym_8611 g) (aux_sym_8611 g) R
variable {g : AuxStruct92}
open Classical in
def auxDef_2809 (γ : aux_sym_5458 g) (v : complexDef_360 g) : complexDef_360 g := if v ∈ g.X then g.a γ v else v
theorem aux_eq_lem_5262 (γ : aux_sym_5458 g) {v : complexDef_360 g} (h : v ∈ g.X) : auxDef_2809 γ v = g.a γ v := if_pos h
def aux_decl_7 (_ : aux_sym_5458 g) (v : complexDef_360 g) : Prop := v ∈ g.X
def aux_sym_2041 (R : Type) [CommRing R] (γ : aux_sym_5458 g) : AuxNs196 g R := (g.ρ γ).map (Int.cast : ℤ → R)
def auxDef_13176 (R : Type) [CommRing R] (γ : aux_sym_5458 g) (b : AuxNs196 g R) : AuxNs196 g R := aux_sym_2041 R γ * b * aux_sym_2041 R γ⁻¹
def aux_sym_86 (v : complexDef_360 g) (y : AuxNs196 g ℂ) : Prop := (1 - g.E) * g.aux_sym_2464.map (MvPolynomial.eval v) * y * g.E = 0
def ev (v : complexDef_360 g) (a : AuxNs196 g ℂ) : AuxNs196 g ℂ :=
  (1 - g.E) * g.aux_sym_2464.map (MvPolynomial.eval v) * a * g.aux_sym_4952.map (MvPolynomial.eval v) * g.E
def complexAnalyticDef_5 : Prop := ∀ (g : AuxStruct92) (v : complexDef_360 g), auxDef_2809 1 v = v ∧ ∀ γ : aux_sym_5458 g, aux_decl_7 γ v → AnalyticAt ℂ (auxDef_2809 γ) v ∧ True ∧ True ∧
  ∀ γ' : aux_sym_5458 g, aux_decl_7 γ' (auxDef_2809 γ v) ∧ auxDef_2809 (γ' * γ) v = auxDef_2809 γ' (auxDef_2809 γ v)
theorem aux_sym_4079 : complexAnalyticDef_5 := fun g v => ⟨by
  by_cases h : v ∈ g.X
  exacts [(aux_eq_lem_5262 1 h).trans (g.law v h).1, if_neg h], fun γ h => by
  obtain ⟨h1, h2, h3⟩ := (g.law v h).2 γ
  exact ⟨h2.congr ((g.op.eventually_mem h).mono fun _ hy => (aux_eq_lem_5262 γ hy).symm), trivial, trivial,
    fun δ => by rw [aux_eq_lem_5262 γ h, aux_eq_lem_5262 _ h, aux_eq_lem_5262 δ h1]; exact ⟨h1, h3 δ⟩⟩⟩
structure AuxNs2909 (g : AuxStruct92) (m : Type) [Fintype m] where
  Γ : Subgroup (aux_sym_5458 g)
  Ω : Set (complexDef_360 g)
  x : complexDef_360 g → m → ℂ
  isOpen : IsOpen Ω
  aux_sym_8917 : ∀ γ ∈ Γ, ∀ v ∈ Ω, aux_decl_7 γ v
  aux_sym_940 : ∀ γ ∈ Γ, ∀ v ∈ Ω, auxDef_2809 γ v ∈ Ω ∧ x (auxDef_2809 γ v) = x v
  aux_sym_5420 : AnalyticOnNhd ℂ x Ω
  aux_sym_8220 : ∀ v ∈ Ω, ∃ f : aux_sym_6959 g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, auxDef_2809 γ v ∈ K'
structure AuxNs4271 {m : Type} [Fintype m] (U : AuxNs2909 g m) (v1 : complexDef_360 g) where
  aux_sym_5986 : complexDef_360 g → AuxNs196 g ℂ
  μ : complexDef_360 g → ℂ
  f : aux_sym_6959 g → m
  W : Set (complexDef_360 g)
  B : aux_sym_6959 g → complexDef_360 g → AuxNs196 g ℂ
  complex_fld_14 : matrixDef_329 ℂ aux_sym_5986 U.Ω
  aux_sym_2144 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ aux_sym_5986 (auxDef_2809 γ v) = κ • (aux_sym_2041 ℂ γ * aux_sym_5986 v)
  flag : ∀ v ∈ U.Ω, aux_sym_86 v (aux_sym_5986 v)
  isOpen : IsOpen W
  mem : v1 ∈ W
  sub : W ⊆ U.Ω
  aux_sym_7565 : ∀ v ∈ W, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)
  complex_fld_19 : AnalyticOnNhd ℂ μ W
  ne : ∀ v ∈ W, μ v ≠ 0 ∧ (aux_sym_5986 v).det ≠ 0
  complex_fld_8 : ∀ k, matrixDef_329 ℂ (B k) W
  conn : ∀ v ∈ W, ∀ w, aux_sym_1133 ℂ (fun y => (μ y)⁻¹ • aux_sym_5986 y) v w =
    ((μ v)⁻¹ • aux_sym_5986 v) * ∑ k, fderiv ℂ (fun y => U.x y (f k)) v w • B k v
  aux_sym_9447 : ∀ j, AuxNs1017 W (fun v p => U.x v (f p)) (fun v => U.x v j)
  aux_sym_5550 : ∀ k i j, AuxNs1017 W (fun v p => U.x v (f p)) (fun v => B k v i j)
abbrev AuxNs473 (g : AuxStruct92) (e : Type) := complexDef_360 g × (e → ℂ)
abbrev aux_sym_953 (g : AuxStruct92) (d e : Type) := (d → ℂ) × AuxNs473 g e
def aux_sym_5466 {e : Type} (γ : aux_sym_5458 g) (q : AuxNs473 g e) : AuxNs473 g e := (auxDef_2809 γ q.1, q.2)
section
variable {G : AuxStruct92} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def aux_sym_9970 (U : AuxNs2909 g m) (Q : AuxNs2290 d (m ⊕ e)) (w : d → ℂ) (q : AuxNs473 g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, aux_sym_7206 (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def aux_sym_4316 (U : AuxNs2909 g m) (Q : AuxNs2290 d (m ⊕ e)) : Set (aux_sym_953 g d e) :=
  {p | ∃ σ : (d → ℂ) → AuxNs473 g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, aux_sym_9970 U Q w (σ w)}
structure MvpolySubgroupComplexStruct6 (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, aux_decl_7 γ p.2.1
  aux_sym_940 : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, aux_sym_5466 γ p.2) ∈ S
  loc : ∀ aux_sym_6643, MvPolynomial.eval aux_sym_6643 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → AuxNs473 g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball aux_sym_6643 r) ∧ ∀ w ∈ Metric.ball aux_sym_6643 r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball aux_sym_6643 r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = aux_sym_5466 γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
def aux_sym_9390 (U : AuxNs2909 G m) (β : ℂ → complexDef_360 G) : Prop := AnalyticOnNhd ℂ β AuxNs14 ∧ Set.MapsTo β AuxNs14 U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ AuxNs14, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def AuxNs5212 (U : AuxNs2909 G m) (φ : complexDef_360 G → ℂ) : Prop := ∀ β, aux_sym_9390 U β → AuxNs4489 fun u => φ (β u)
def mvpolyIdealComplexDef_7 (U : AuxNs2909 G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def AuxNs163 (U : AuxNs2909 G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = auxDef_2809 γ v
end
structure Lift {G : AuxStruct92} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e))
    (β : ℂ → aux_sym_953 G d e) : Prop where
  aux_sym_5420 : AnalyticOnNhd ℂ β AuxNs14
  mem : ∀ u ∈ AuxNs14, β u ∈ S
  aux_sym_939 : ∃ C : ℝ, ∀ u ∈ AuxNs14, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
section
variable {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : AuxNs2909 g m} {v1 : complexDef_360 g}
def AuxNs4271.G (C : AuxNs4271 U v1) (v : complexDef_360 g) : AuxNs196 g ℂ := (C.μ v)⁻¹ • C.aux_sym_5986 v
structure AuxStruct28 (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) : Prop where
  pos : 0 < ρ
  complex_dist_fld_2 : AnalyticOnNhd ℂ α (ball 0 ρ)
  mem : Set.MapsTo α (ball 0 ρ) C.W
  aux_sym_5950 : AnalyticOnNhd ℂ a (ball 0 ρ)
  ind : AuxNs5657 (ball 0 ρ) a
  ne : Nonempty d1
  dist_fld_13 : ∀ p, AuxNs1017 (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => α u p)
  aux_sym_9447 : ∀ j, AuxNs1017 (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => U.x (α u) j)
  dist_fld_12 : ∀ i j, AuxNs1017 (ball 0 ρ) a (fun u => C.G (α u) i j)
structure AuxNs153 (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) where
  Δ : Set ℂ
  D : Set (d1 ⊕ d2 → ℂ)
  Q : AuxNs2290 (d1 ⊕ d2) (m ⊕ aux_sym_8611 g × aux_sym_8611 g)
  σ : (d1 ⊕ d2 → ℂ) → complexDef_360 g
  ξ : (d1 ⊕ d2 → ℂ) → m → ℂ
  aux_sym_7426 : (d1 ⊕ d2 → ℂ) → AuxNs196 g ℂ
  aux_sym_8474 : ConvexComplexStruct a Δ D
  sub : Δ ⊆ ball 0 ρ
  aux_sym_8472 : ∀ u ∈ Δ, ∃ i, deriv (fun t => a t (.inl i)) u ≠ 0
  complex_fld_6 : AnalyticOnNhd ℂ σ D
  complex_fld : AnalyticOnNhd ℂ ξ D
  aux_sym_8735 : matrixDef_329 ℂ aux_sym_7426 D
  fld_1247 : ∀ p, complexDef_202 D fun w => σ w p
  aux_sym_2835 : ∀ w ∈ D, MvPolynomial.eval w Q.h ≠ 0 ∧
    ∀ j, aux_sym_7206 (Q.P j) w (Sum.elim (ξ w) (fun e : aux_sym_8611 g × aux_sym_8611 g => aux_sym_7426 w e.1 e.2) j) = 0
  val : ∀ u ∈ Δ, σ (a u) = α u ∧ ξ (a u) = U.x (α u) ∧ aux_sym_7426 (a u) = C.G (α u)
structure AuxStruct121 (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) extends AuxNs153 C α ρ a where
  s : (d1 ⊕ d2 → ℂ) → complexDef_360 g
  aux_sym_6307 : AnalyticOnNhd ℂ s D
  aux_sym_1312 : ∀ w ∈ D, s w ∈ C.W ∧ (aux_sym_7426 w).det ≠ 0 ∧ ∀ p, U.x (s w) (C.f p) = ξ w (C.f p)
  aux_sym_5600 : ∀ u ∈ Δ, s (a u) = α u
def AuxStruct121.c {C : AuxNs4271 U v1} {α : ℂ → complexDef_360 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ} (X : AuxStruct121 C α ρ a)
    (w : d1 ⊕ d2 → ℂ) : AuxNs196 g ℂ := X.aux_sym_7426 w * (C.G (X.s w))⁻¹
end
def auxDef_13623 : Prop := ∀ (g : AuxStruct92) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : AuxNs2909 g m)
  (Q : AuxNs2290 d (m ⊕ e)) (aux_sym_6643 : d → ℂ) (q0 : AuxNs473 g e), aux_sym_9970 U Q aux_sym_6643 q0 → ∃ σ : (d → ℂ) → AuxNs473 g e,
    AnalyticAt ℂ σ aux_sym_6643 ∧ σ aux_sym_6643 = q0 ∧ ∀ᶠ p in 𝓝 (aux_sym_6643, q0), aux_sym_9970 U Q p.1 p.2 → p.2 = σ p.1
def auxDef_3502 : Prop := AuxNs195 → complexAnalyticDerivDef_5 → auxDef_13623
def mvpolyComplexEventuallyDef_6 : Prop := ∀ (g : AuxStruct92) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : AuxNs2909 g m)
  (Q : AuxNs2290 d (m ⊕ e)) (aux_sym_6643 : d → ℂ), MvPolynomial.eval aux_sym_6643 Q.h ≠ 0 → ∃ K : Set (AuxNs473 g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 aux_sym_6643, ∀ q, aux_sym_9970 U Q w q → ∃ γ ∈ U.Γ, aux_sym_5466 γ q ∈ K
def mvpolyComplexDistDef_2 : Prop := ∀ (g : AuxStruct92) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : AuxNs2909 g m)
  (Q : AuxNs2290 d (m ⊕ e)) (aux_sym_6643 : d → ℂ), MvPolynomial.eval aux_sym_6643 Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → AuxNs473 g e) × Set (AuxNs473 g e)), 𝓑.Finite ∧
      (∀ w ∈ ball aux_sym_6643 r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball aux_sym_6643 r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball aux_sym_6643 r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, aux_sym_9970 U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball aux_sym_6643 r, ∀ q, aux_sym_9970 U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, aux_sym_5466 γ q ∈ b.2
def auxDef_527 : Prop := auxDef_13623 → mvpolyComplexEventuallyDef_6 → mvpolyComplexDistDef_2
def AuxNs335 : Prop := ∀ (g : AuxStruct92) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : AuxNs2909 g m)
  (Q : AuxNs2290 d (m ⊕ e)), MvpolySubgroupComplexStruct6 Q.h (aux_sym_4316 U Q) U.Γ
def auxDef_442 : Prop := complexAnalyticDef_5 → auxDef_13623 → mvpolyComplexDistDef_2 → AuxNs335
def auxDef_11752 : Prop := ∀ (g : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → ∀ p ∈ S,
    ∃ h_step_30661 ≤ Γ, MvpolySubgroupComplexStruct6 h (connectedComponentIn S p) h_step_30661
def aux_decl_742 : Prop := complexAnalyticDef_5 → auxDef_11752
def auxDef_1825 : Prop := ∀ (g : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def aux_decl_746 : Prop := mvpolyComplexEvalDef_10 → auxDef_1825
def auxDef_14008 : Prop := ∀ (g : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → IsPreconnected S → ∀ F : aux_sym_953 g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ aux_sym_6643 σ, ContinuousAt σ aux_sym_6643 ∧ ∀ᶠ w in 𝓝 aux_sym_6643, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def auxDef_9425 : Prop := complexAnalyticDef_5 → auxDef_14008
def mvpolySubgroupComplexDef_12 : Prop := ∀ (g : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def auxDef_10046 : Prop := complexAnalyticDef_5 → mvpolySubgroupComplexDef_12
def mvpolySubgroupComplexDef_14 : Prop := ∀ (g : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f AuxNs14 →
    (∀ u ∈ AuxNs14, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ AuxNs14, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → AuxNs473 g e, AnalyticOnNhd ℂ β AuxNs14 ∧ β u0 = q ∧ ∀ u ∈ AuxNs14, (f u, β u) ∈ S
def auxDef_9765 : Prop := complexAnalyticDef_5 → mvpolySubgroupComplexDef_12 → mvpolySubgroupComplexDef_14
def mvpolySubgroupComplexDef_6 : Prop := ∀ (g : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → IsPreconnected S → ∀ F F' : aux_sym_953 g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def auxDef_2747 : Prop := auxDef_14008 → mvpolySubgroupComplexDef_6
def aux_sym_10335 : Prop := ∀ (g : AuxStruct92) (m d : Type) [Fintype m] [Fintype d] (U : AuxNs2909 g m) (Q : AuxNs2290 d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, aux_sym_7206 (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (aux_sym_6643 : d → ℂ) (σ : (d → ℂ) → AuxNs473 g Empty), AnalyticAt ℂ σ aux_sym_6643 ∧
      ∀ᶠ w in 𝓝 aux_sym_6643, aux_sym_9970 U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def auxDef_2884 : Prop := mvpolyComplexEvalDef_10 → mvpolyComplexDistDef_2 → aux_sym_10335
def aux_sym_4995 : Prop := ∀ (g : AuxStruct92) (m : Type) [Fintype m] (U : AuxNs2909 g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (aux_sym_953 g (Fin n) Empty)) (Γ : Subgroup (aux_sym_5458 g)), P.IsPrime →
    AuxNs5657 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, AuxNs1017 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → MvpolySubgroupComplexStruct6 h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def auxDef_7386 : Prop := aux_sym_9078.mvpolyIdealComplexDef_48 → aux_sym_4354 → aux_sym_4995
def mvpolyIdealSubgroupDef : Prop := ∀ (G : AuxStruct92) (m : Type) [Fintype m] (U : AuxNs2909 G m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (Q : AuxNs2290 (Fin n) (m ⊕ Empty))
    (S : Set (aux_sym_953 G (Fin n) Empty)) (Γ : Subgroup (aux_sym_5458 G)), Γ ≤ U.Γ ∧ MvpolySubgroupComplexStruct6 Q.h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, aux_sym_9970 U Q p.1 p.2 ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) Q.h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def auxDef_9882 : Prop := complexFinsetDef_20 → mvpolyPolyComplexDef_3 → AuxNs335 → auxDef_11752 → auxDef_14008 → aux_sym_5369 → aux_sym_10335 → aux_sym_4995 → mvpolyIdealSubgroupDef
def aux_sym_5841 : Prop := ∀ (g : AuxStruct92) (m : Type) [Fintype m] (U : AuxNs2909 g m) (α : ℂ → complexDef_360 g) (C : AuxNs4271 U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (aux_sym_6959 g ⊕ aux_sym_6959 g)) (t : Finset (aux_sym_8611 g × aux_sym_8611 g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), AuxStruct28 C α ρ a ∧
      mvpolyComplexEventuallyDef_8 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def auxDef_12466 : Prop := aux_sym_10678 → mvpolyPolyComplexDef_6 → mvpolyPolyComplexDef_13 → complexFinsetDef_20 → aux_sym_5841
def complexDef_286 : Prop := ∀ (g : AuxStruct92) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : AuxNs2909 g m) (v1 : complexDef_360 g)
  (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), AuxStruct28 C α ρ a → Nonempty (AuxNs153 C α ρ a)
def auxDef_10598 : Prop := AuxNs195 → aux_sym_10678 → mvpolyPolyComplexDef_3 → complexDef_286
def complexDef_340 : Prop := ∀ (g : AuxStruct92) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : AuxNs2909 g m) (v1 : complexDef_360 g)
  (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), AuxStruct28 C α ρ a → AuxNs153 C α ρ a → Nonempty (AuxStruct121 C α ρ a)
def auxDef_11691 : Prop := aux_sym_4540 → complexAnalyticDerivDef_5 → complexDef_340
def complexDerivDef_4 : Prop := ∀ (g : AuxStruct92) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : AuxNs2909 g m) (v1 : complexDef_360 g)
  (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), AuxStruct28 C α ρ a → ∀ X : AuxStruct121 C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ aux_sym_86 (X.σ w) (X.aux_sym_7426 w) ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def auxDef_3551 : Prop := aux_sym_3759 → aux_sym_10678 → mvpolyPolyComplexDef_6 → mvpolyPolyComplexDef_13 → aux_sym_7669 → complexDerivDef_4
def aux_sym_10289 : Prop := ∀ (g : AuxStruct92) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : AuxNs2909 g m) (v1 : complexDef_360 g) (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : AuxStruct121 C α ρ a),
    matrixDef_329 ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, complexDef_202 X.D fun w => aux_sym_165 X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      aux_sym_165 X.c i w = aux_sym_1133 ℂ X.aux_sym_7426 w (Pi.single i 1) * (X.aux_sym_7426 w)⁻¹
def auxDef_981 : Prop := aux_sym_4540 → aux_sym_9513 → aux_sym_3759 → mvpolyPolyComplexDef_6 → mvpolyPolyComplexDef_13 → aux_sym_7669 → aux_sym_10289
def complexDef_538 : Prop := ∀ (g : AuxStruct92) (d : Type) [Fintype d] (aux_sym_7426 : (d → ℂ) → AuxNs196 g ℂ) (σ : (d → ℂ) → complexDef_360 g) (w z : d → ℂ),
  matrixDef_329 ℂ aux_sym_7426 {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, aux_sym_86 (σ y) (aux_sym_7426 y)) →
    (aux_sym_7426 w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (σ w) (aux_sym_1133 ℂ aux_sym_7426 w z * (aux_sym_7426 w)⁻¹) = 0
def auxDef_10916 : Prop := aux_sym_4540 → complexDef_538
def complexSumDef_40 : Prop := ∀ (g : AuxStruct92) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : complexDef_360 g) (ω : d1 ⊕ d2 → AuxNs196 g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (AuxNs196 g ℂ), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def AuxNs475 : Prop := ∀ (g : AuxStruct92) (m d : Type) [Fintype m] [Fintype d] (U : AuxNs2909 g m) (v1 : complexDef_360 g) (C : AuxNs4271 U v1)
  (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d (aux_sym_8611 g × aux_sym_8611 g))) (Γ : Subgroup (aux_sym_5458 g)) (𝔥 : Submodule ℂ (AuxNs196 g ℂ))
  (s : (d → ℂ) → complexDef_360 g) (aux_sym_7426 : (d → ℂ) → AuxNs196 g ℂ) (aux_sym_6643 : d → ℂ), MvpolySubgroupComplexStruct6 h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s aux_sym_6643 → matrixDef_329 ℂ aux_sym_7426 {aux_sym_6643} → aux_sym_7426 aux_sym_6643 = C.G (s aux_sym_6643) →
    (∀ᶠ w in 𝓝 aux_sym_6643, (w, s w, fun e : aux_sym_8611 g × aux_sym_8611 g => aux_sym_7426 w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ aux_sym_7426 w * (C.G (s w))⁻¹ ∈ aux_sym_4554 𝔥) →
    ∀ γ ∈ Γ, complexDef_221 𝔥 (auxDef_13176 ℂ γ)
def aux_decl_861 : Prop := aux_sym_4540 → auxDef_14008 → AuxNs475
def auxDef_11668 : Prop := ∀ (g : AuxStruct92) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : AuxNs2909 g m) (v1 : complexDef_360 g) (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    AuxStruct28 C α ρ a → ∀ X : AuxStruct121 C α ρ a, ∃ aux_sym_8753 ∈ X.Δ, ∃ (S : Set (aux_sym_953 g (d1 ⊕ d2) (aux_sym_8611 g × aux_sym_8611 g)))
      (Γ : Subgroup (aux_sym_5458 g)) (𝔥 : Submodule ℂ (AuxNs196 g ℂ)) (E : Submodule ℂ (AuxNs196 g ℂ)),
      Γ ≤ U.Γ ∧ MvpolySubgroupComplexStruct6 X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : aux_sym_8611 g × aux_sym_8611 g => X.aux_sym_7426 w e.1 e.2) ∈ S ∧ ∀ j, aux_sym_165 X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => aux_sym_165 X.c i (a aux_sym_8753)) ∧ matrixSubmoduleComplexDef_5 𝔥 ∧ (∀ γ ∈ Γ, complexDef_221 𝔥 (auxDef_13176 ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (α aux_sym_8753) b ∈ E
def auxDef_2713 : Prop := AuxNs335 → auxDef_11752 → complexDerivDef_4 → aux_sym_10289 → aux_sym_10729 → aux_sym_7296 → complexDef_538 → complexSumDef_40 → AuxNs475 → auxDef_11668
def mvpolySubgroupComplexDef_21 : Prop := ∀ (G : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e))
  (Γ : Subgroup (aux_sym_5458 G)), MvpolySubgroupComplexStruct6 h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f AuxNs14 →
    (∀ u ∈ AuxNs14, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → AuxNs473 G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β AuxNs14 ∧ ∀ u ∈ AuxNs14, (f u, β u) ∈ S) ∧
      ∀ u ∈ AuxNs14, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = aux_sym_5466 γ (β u)
def auxDef_633 : Prop := complexAnalyticDef_5 → mvpolySubgroupComplexDef_14 → mvpolySubgroupComplexDef_21
def mvpolySubgroupComplexDef_22 : Prop := ∀ (G : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e))
  (Γ : Subgroup (aux_sym_5458 G)), MvpolySubgroupComplexStruct6 h S Γ → IsPreconnected S → ∀ φ : aux_sym_953 G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, aux_sym_5466 γ p.2) = φ p) →
    (∀ (β : ℂ → aux_sym_953 G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ aux_sym_2369 (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → complexDef_487 fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def auxDef_2598 : Prop := auxDef_1825 → auxDef_14008 → AuxNs452 → mvpolySubgroupComplexDef_21 → mvpolySubgroupComplexDef_22
def aux_sym_10454 : Prop := ∀ (G : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e))
  (Γ : Subgroup (aux_sym_5458 G)), MvpolySubgroupComplexStruct6 h S Γ → IsPreconnected S → ∀ φ : aux_sym_953 G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → aux_sym_953 G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def auxDef_2349 : Prop := auxDef_14008 → aux_sym_10454
def auxDef_692 : Prop := ∀ (G : AuxStruct92) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : AuxNs2909 G m) (Q : AuxNs2290 d (m ⊕ e))
  (S : Set (aux_sym_953 G d e)) β, (∀ p ∈ S, aux_sym_9970 U Q p.1 p.2) → Lift Q.h S β →
    aux_sym_9390 U (fun u => (β u).2.1) ∧ ∀ j, AuxNs4489 fun u => (β u).2.2 j

end aux_sym_6671.aux_sym_298
