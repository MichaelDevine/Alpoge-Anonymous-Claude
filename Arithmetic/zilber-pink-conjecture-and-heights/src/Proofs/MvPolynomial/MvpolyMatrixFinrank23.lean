import Proofs.MvPolynomial.MvpolyMatrixTrace12
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq39
import Proofs.MvPolynomial.MvpolyMatrixFinrankEqZero3
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.N
open Matrix Complex Filter Topology Metric MvPolynomial aux_sym_6671 aux_sym_6671.N aux_sym_6671.N.MatrixDetNs5 aux_sym_6671.aux_sym_2902.aux_sym_6279 AuxNs6218
open aux_sym_9078 (aux_sym_3628 mvpolyComplexDistDef_12 aux_sym_8435)
open aux_sym_6671.N.AuxNs1064 (mvpolySubalgebraComplexDef_4 aux_sym_283 aux_sym_3129)
open aux_sym_6671.N.MatrixDetNs35 (aux_sym_260 aux_sym_231)
open aux_sym_6671.aux_sym_8411 (aux_decl_406)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {ι σ : Type} [Fintype ι] [Fintype σ] {S : Set (ι ⊕ σ → ℂ)}
def aux_sym_3127 (S : Set (ι ⊕ σ → ℂ)) (w : ι → ℂ) (s Δ : σ → ℂ) : Prop :=
  ∀ f ∈ mvpolySubalgebraComplexDef_4 (ι ⊕ σ), (∀ u ∈ S, f u = 0) → deriv (fun e : ℂ => f (Sum.elim w (s + e • Δ))) 0 = 0
theorem finrank_complex_of_submodule_lem (ta : aux_sym_9078.aux_sym_5722) {a : ℕ} {w : ℂ → ι → ℂ} {s : ℂ → σ → ℂ} (h1 : aux_sym_8435 w) (h2 : aux_sym_8435 s) (h3 : mvpolyComplexDistDef_12 a w)
    (hS : ∀ t ∈ ball (0 : ℂ) 1, Sum.elim (w t) (s t) ∈ S) {U : Submodule ℂ (σ → ℂ)} (h4 : ∀ Δ, aux_sym_3127 S (w 0) (s 0) Δ → Δ ∈ U) :
    mvpolyComplexDistDef_12 (a + Module.finrank ℂ U) s := by
  let e := Fintype.equivFin σ
  let φ := LinearEquiv.funCongrLeft ℂ ℂ e
  have := ta ι {P : MvPolynomial (ι ⊕ σ) ℂ // ∀ u ∈ S, eval u P = 0} _ a w (fun t => s t ∘ e.symm)
    (fun P => rename (Sum.map id e) P.1) (U.map φ.symm.toLinearMap) h1 (fun i => h2 (e.symm i)) h3
    (fun P t ht => by simpa [eval_rename, Sum.elim_comp_map, Function.comp_assoc] using P.2 _ (hS t ht))
    fun y hy => ⟨φ y, h4 _ fun f ⟨P, hP⟩ z => by
      refine Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (hy ⟨P, fun u m => (hP u).trans (z u m)⟩)
      rw [eval_rename, Sum.elim_comp_map, ← hP]
      exact congrArg (fun x => eval (Sum.elim (w 0) x) P) (funext fun p => by simp [φ]), φ.symm_apply_apply y⟩
  rw [LinearEquiv.finrank_map_eq] at this
  exact fun j => (this (e ∘ j)).imp fun P a => ⟨a.1, fun t ht => by simpa using a.2 t ht⟩
theorem aux_sym_215 (s Δ : σ → ℂ) : HasDerivAt (fun e : ℂ => s + e • Δ) Δ 0 := by
  simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const Δ).const_add s
variable {w : ι → ℂ} {s Δ : σ → ℂ}
theorem of_complex_deriv_lem_9 {β : ℂ → σ → ℂ} (h : HasDerivAt β Δ 0) (m : ∀ᶠ t in 𝓝 0, Sum.elim w (β t) ∈ S) : aux_sym_3127 S w (β 0) Δ := by
  rintro f ⟨P, hP⟩ z
  have c := fun β (h : HasDerivAt β Δ 0) => (aux_sym_2832.N.aux_decl_49 (x := fun t => Sum.elim w (β t)) (y := Sum.elim 0 Δ)
    (Sum.rec (fun i => hasDerivAt_const _ (w i)) (hasDerivAt_pi.1 h)) P).deriv
  simp only [hP] at c
  rw [c _ (aux_sym_215 _ _), zero_smul, add_zero, ← c β h, EventuallyEq.deriv_eq (f := fun _ => 0) (m.mono fun t u => z _ u), deriv_const]
omit [Fintype ι] [Fintype σ] in
theorem aux_lem_8268 : aux_sym_9621 (mvpolySubalgebraComplexDef_4 (ι ⊕ σ)) fun x j => x (.inr j) := fun j => aux_mem_lem_1990 (Sum.inr j)
theorem of_subalgebra_complex_lem_8 {X κ : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {f : X → κ → ℂ} (h : aux_sym_9621 𝓡 f) (a : κ → ℂ) : aux_sym_9621 𝓡 fun x => f x - a :=
  fun j => sub_mem (h j) (aux_sym_9621.const a j)
omit [Fintype ι] in
theorem eq_zero_of_linear_map_complex_lem_6 {κ : Type} (h : aux_sym_3127 S w s Δ) (L : (σ → ℂ) →ₗ[ℂ] κ → ℂ) (z : ∀ u ∈ S, L (fun j => u (.inr j)) = 0) : L Δ = 0 :=
  funext fun k => by
    have : deriv (fun e : ℂ => L (s + e • Δ) k) 0 = 0 := h _ (of_linear_map_complex_lem_3 aux_lem_8268 L k) fun u m => congrFun (z u m) k
    simpa using this
end
theorem aux_sym_8621 {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (φ : V →ₗ[ℂ] W) {T B : Submodule ℂ V} {A : Submodule ℂ W} (h : ∀ x ∈ T, φ x ∈ A ∧ (φ x = 0 → x ∈ B)) :
    Module.finrank ℂ T ≤ Module.finrank ℂ B + Module.finrank ℂ A := by
  rw [← (φ ∘ₗ T.subtype).finrank_range_add_finrank_ker, add_comm, ← Submodule.finrank_map_subtype_eq]
  exact add_le_add (Submodule.finrank_mono fun _ ⟨x, a, e⟩ => e ▸ (h _ x.2).2 a)
    (Submodule.finrank_mono fun _ ⟨x, e⟩ => e ▸ (h _ x.2).1)

section
variable {D : AuxStruct54} {y y' : aux_sym_3583 D.n ℝ} {c : aux_sym_5046 D.n ℂ} {ξ : aux_sym_3583 D.n ℂ}
def aux_sym_6886 (y : aux_sym_3583 D.n ℝ) (c : aux_sym_5046 D.n ℂ) (ξ w : aux_sym_3583 D.n ℂ) : aux_sym_3583 D.n ℂ := D.pm y *ᵥ (aux_sym_260 (D.e2 ξ) *ᵥ (c *ᵥ w))
theorem of_subalgebra_complex_lem_2 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {c : X → aux_sym_5046 D.n ℂ} {ξ w : X → aux_sym_3583 D.n ℂ} (h1 : aux_sym_5904 𝓡 c) (h2 : aux_sym_9621 𝓡 ξ)
    (h3 : aux_sym_9621 𝓡 w) : aux_sym_9621 𝓡 fun x => aux_sym_6886 y (c x) (ξ x) (w x) := (aux_sym_5904.const _).aux_sym_192 ((of_complex_lem_37 h2.e2).aux_sym_192 (h1.aux_sym_192 h3))
theorem of_subalgebra_complex_lem_7 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {c : X → aux_sym_5046 D.n ℂ} (h : aux_sym_5904 𝓡 c) (N : ℕ) : aux_sym_5904 𝓡 fun x => aux_decl_406 N (c x) :=
  fun i j => sub_mem (aux_sym_5904.const ((N : ℂ) • (1 : aux_sym_5046 D.n ℂ)) i j) (h i j)
theorem aux_lem_18550 (aux_sym_1524 : N.auxDef_11238) (z : y ∈ D.X) (u : AuxNs120 D (D.e2 ξ)) (t : complexDef_122 D (D.e2 ξ) y y') (k : D.AuxNs5301 c y') (N : ℕ) :
    aux_sym_6886 y (aux_decl_406 N c) ξ (D.e2 ξ *ᵥ aux_sym_135 y) = 0 := by
  have aux_sym_4183 := (aux_sym_8411.aux_lem_27724 y).pm (by ring)
  have aux_sym_9236 := congrArg (· *ᵥ aux_sym_135 y) ((((((aux_sym_1524 D).2.2 _ z).2.2.2 _ _ u t).2.2 _).1 k).1)
  simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, aux_sym_4183, sub_zero, zero_mulVec, inv_eq_right_inv (aux_sym_231 u)] at aux_sym_9236
  rw [aux_sym_6886, aux_decl_406, sub_mulVec, mulVec_sub, mulVec_sub, aux_sym_9236, sub_zero, smul_mulVec, one_mulVec, mulVec_smul, mulVec_mulVec (aux_sym_135 _),
    mul_eq_one_comm.1 (aux_sym_231 u), one_mulVec, mulVec_smul, aux_sym_4183, smul_zero]
theorem aux_lem_17191 (z : y ∈ D.X) (h1 : c * D.aux_sym_905 y = D.aux_sym_905 y * c) (h2 : c *ᵥ aux_sym_135 y = 0)
    (e : ∀ i, deriv (fun e : ℂ => aux_sym_6886 y c (e • ξ) (D.e2 (e • ξ) *ᵥ aux_sym_135 y) i) 0 = 0) : c *ᵥ (D.pm y *ᵥ ξ) = 0 := by
  have i0 : ∀ a b : aux_sym_3583 D.n ℂ, aux_sym_9621 (subalgebraComplexAnalyticDef_2 (0 : ℂ)) fun e => a + e • b := fun a b => complex_analytic_iff_lem_4.2 (by fun_prop)
  have aux_sym_5420 := of_subalgebra_complex_lem_2 (y := y) (aux_sym_5904.const c) (i0 0 ξ) (i0 (ad D.L ℂ ξ *ᵥ aux_sym_135 y) ((2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ (ad D.L ℂ ξ *ᵥ aux_sym_135 y)))
  have e0 : D.pm y *ᵥ (c *ᵥ (ad D.L ℂ ξ *ᵥ aux_sym_135 y)) = 0 := funext fun i => by
    have := ((hasDerivAt_id' (0 : ℂ)).fun_mul (AnalyticAt.differentiableAt (aux_sym_5420 i)).hasDerivAt).deriv
    simp only [aux_sym_6886, zero_smul, MatrixTraceNs9.aux_eq_lem_2190, MatrixDetNs35.aux_decl_69, one_mulVec, add_zero, zero_add, one_mul, zero_mul] at this
    refine this.symm.trans (Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (e i))
    simp only [aux_sym_6886, aux_sym_8411.complex_eq_lem_11, aux_sym_8411.aux_sym_8511, smul_mulVec, mulVec_add, mulVec_smul, h2, zero_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [aux_sym_8411.aux_sym_144, mulVec_mulVec, ← show c * D.pm y = D.pm y * c from ((((show Commute c _ from h1).smul_right I).sub_right
    ((show Commute c _ from h1).pow_right 2)).smul_right _), ← mulVec_mulVec, mulVec_neg, mulVec_mulVec ξ, ← AuxStruct54.aux_sym_905,
    (aux_sym_8411.aux_eq_lem_15222 z).2.1, smul_mulVec, neg_smul, neg_neg, mulVec_smul] at e0
  exact (smul_eq_zero.1 e0).resolve_left I_ne_zero
end

variable {g r : ℕ} {B : AuxNs6218 g}
abbrev AuxNs165 (B : AuxNs6218 g) (r : ℕ) := aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n → ℂ
def aux_sym_341 : AuxNs165 B r →ₗ[ℂ] aux_sym_3628 (g + r) := ⟨⟨fun Δ => of fun i j => Δ (.inl (i, j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def aux_sym_1112 : AuxNs165 B r →ₗ[ℂ] aux_sym_3583 B.D.n ℂ := LinearMap.funLeft ℂ ℂ .inr
def aux_sym_8261 (n : aux_sym_3628 g →ₗ[ℂ] aux_sym_3583 B.aux_sym_9779.n ℂ) : AuxNs165 B r →ₗ[ℂ] aux_sym_3583 B.E.n ℂ := linearMapDef_122 ℂ B.e ∘ₗ (n ∘ₗ linearMapComplexDef_44 ∘ₗ aux_sym_341).prod aux_sym_1112
def aux_sym_7328 (B : AuxNs6218 g) (r : ℕ) : Set (aux_sym_6119 B r ⊕ (aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n) → ℂ) :=
  {u | ∃ x ∈ B.X r, ∃ d, B.E.AuxNs5301 (aux_sym_10539 d) (B.aux_decl_311 x) ∧ u = Sum.elim d (aux_decl_368 x)}
def aux_sym_6854 (n : aux_sym_3628 g →ₗ[ℂ] aux_sym_3583 B.aux_sym_9779.n ℂ) (c : aux_sym_5046 B.E.n ℂ) (p : B.P r) : Submodule ℂ (AuxNs165 B r) :=
  LinearMap.eqLocus ((transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ∘ₗ aux_sym_341) aux_sym_341 ⊓ LinearMap.eqLocus ((B.D.pm B.D.y₀).mulVecLin ∘ₗ aux_sym_1112) aux_sym_1112 ⊓
    LinearMap.ker (c.mulVecLin ∘ₗ (B.E.pm (B.aux_decl_311 p)).mulVecLin ∘ₗ aux_sym_8261 n)
theorem iff_of_linear_map_complex_lem {n : aux_sym_3628 g →ₗ[ℂ] aux_sym_3583 B.aux_sym_9779.n ℂ} {c : aux_sym_5046 B.E.n ℂ} {p : B.P r} (Δ : AuxNs165 B r) : Δ ∈ aux_sym_6854 n c p ↔ (aux_sym_341 Δ).IsSymm ∧
    B.D.pm B.D.y₀ *ᵥ aux_sym_1112 Δ = aux_sym_1112 Δ ∧ c *ᵥ (B.E.pm (B.aux_decl_311 p) *ᵥ aux_sym_8261 n Δ) = 0 := and_assoc
variable (a : AuxStruct182) (b : AuxStruct44) {n : aux_sym_3628 g →ₗ[ℂ] aux_sym_3583 B.aux_sym_9779.n ℂ} (ν : aux_sym_4414 B.aux_sym_9779 B.π n) {p x : B.P r} (hp : p ∈ B.X r) {Δ : AuxNs165 B r}
include b hp
section
include ν
theorem aux_sym_110 (hx : x ∈ B.X r) :
    AuxNs120 B.E (B.E.e2 (aux_sym_8261 n (aux_decl_368 x - aux_decl_368 p))) ∧ complexDef_122 B.E (B.E.e2 (aux_sym_8261 n (aux_decl_368 x - aux_decl_368 p))) (B.aux_decl_311 p) (B.aux_decl_311 x) := by
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_8411.aux_sym_7565 b.ch b.aut aux_sym_3129 hp.2
  obtain ⟨l1, -, aux_sym_2187⟩ := aux_sym_8411.aux_sym_7565 b.ch b.aut aux_sym_3129 hx.2
  have w : aux_sym_8411.aux_sym_7418 B.D.y₀ (-I) (B.D.co B.D.y₀ x.2 - B.D.co B.D.y₀ p.2) := by rw [aux_sym_8411.aux_sym_7418, mulVec_sub, aux_sym_5336, l1, smul_sub]
  have u := (b.aut _).1 _ ((pow_three _).trans (aux_sym_8411.aux_sym_9805 aux_sym_3129 w w w))
  rw [show aux_sym_8261 n (aux_decl_368 x - aux_decl_368 p) = aux_sym_5035 B.e (n (aux_sym_2832.aux_sym_358 x.1 - aux_sym_2832.aux_sym_358 p.1)) (B.D.co B.D.y₀ x.2 - B.D.co B.D.y₀ p.2) from rfl, complex_eq_lem_179 B.aux_sym_10405]
  refine ⟨complex_lem_355 B.aux_sym_10405 ((b.aut _).1 _ (ν.nil _)) u, complex_lem_315 B.aux_sym_10405 (ν.tr _ hp.1.2 _ hx.1.2)
    (((((b.aut _).2.2 _ aux_sym_3129).2.2.2 _ _ aux_sym_5555 aux_sym_3657).2.1 _ _ u).2 ?_)⟩
  rwa [← aux_sym_8411.aux_eq_lem_10759 aux_sym_3129 w aux_sym_5336, sub_add_cancel]

theorem mem_of_complex_lem_93 {N : ℕ} {d : aux_sym_6119 B r → ℂ} (h1 : aux_decl_406 N (aux_sym_10539 d) * B.E.aux_sym_905 (B.aux_decl_311 p) = B.E.aux_sym_905 (B.aux_decl_311 p) * aux_decl_406 N (aux_sym_10539 d))
    (h2 : aux_decl_406 N (aux_sym_10539 d) *ᵥ aux_sym_135 (B.aux_decl_311 p) = 0) (h : aux_sym_3127 (aux_sym_7328 B r) d (aux_decl_368 p) Δ) : Δ ∈ aux_sym_6854 n (aux_decl_406 N (aux_sym_10539 d)) p := by
  have e1 := eq_zero_of_linear_map_complex_lem_6 h (auxDef_10998 ∘ₗ ((transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ∘ₗ aux_sym_341 - aux_sym_341)) (by
    rintro _ ⟨x, hx, d, -, rfl⟩
    exact funext fun e => show x.1 e.2 e.1 - x.1 e.1 e.2 = 0 from sub_eq_zero.2 (hx.1.1.apply _ _))
  have e2 := eq_zero_of_linear_map_complex_lem_6 h ((B.D.pm B.D.y₀).mulVecLin ∘ₗ aux_sym_1112 - aux_sym_1112) (by
    rintro _ ⟨x, hx, d, -, rfl⟩
    exact sub_eq_zero.2 (((b.ch _).1 _ aux_sym_3129).2 _ hx.2).1)
  refine (iff_of_linear_map_complex_lem _).2 ⟨IsSymm.ext fun i j => sub_eq_zero.1 (congrFun e1 (i, j)), sub_eq_zero.1 e2, aux_lem_17191 (aux_lem_4089 hp) h1 h2 fun i => ?_⟩
  have q : aux_sym_9621 (mvpolySubalgebraComplexDef_4 (aux_sym_6119 B r ⊕ (aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n))) fun u => aux_sym_8261 n ((fun j => u (.inr j)) - aux_decl_368 p) :=
    of_linear_map_complex_lem_3 (of_subalgebra_complex_lem_8 aux_lem_8268 (aux_decl_368 p)) (aux_sym_8261 n)
  have q' : aux_sym_5904 (mvpolySubalgebraComplexDef_4 (aux_sym_6119 B r ⊕ (aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n))) fun u => aux_decl_406 N (aux_sym_10539 fun e => u (.inl e)) :=
    of_subalgebra_complex_lem_7 (fun i j => aux_mem_lem_1990 (Sum.inl (Sum.inr (i, j)))) N
  have := h _ (of_subalgebra_complex_lem_2 (y := B.aux_decl_311 p) q' q (q.e2.aux_sym_192 (aux_sym_9621.const (aux_sym_135 (B.aux_decl_311 p)))) i) (by
    rintro _ ⟨x, hx, d, k, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr, aux_lem_18550 b.aut (aux_lem_4089 hp) (aux_sym_110 b ν hp hx).1 (aux_sym_110 b ν hp hx).2 k N, Pi.zero_apply])
  simpa only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel_left, map_smul] using this

include a in
theorem aux_eq_lem_613 (aux_sym_1247 : convexMvpolyDetDef) {U : aux_sym_5898 B.E.n} {N : ℕ} {v : aux_sym_6119 B r → ℤ} (pj : B.E.AuxNs244 U N (aux_sym_10539 v)) (hU : B.E.aux_sym_7570 U (B.aux_decl_311 p))
    {𝔭 : aux_sym_9078.Lie (g + r)} (h1 : ∀ A, A ∈ 𝔭 ↔ aux_sym_2832.auxDef_2505 A) (h2 : aux_sym_2832.aux_sym_5787 𝔭 p.1) (h3 : aux_sym_2832.aux_sym_179 𝔭 p.1 = aux_sym_2832.aux_sym_10858 g r)
    (h : aux_sym_3127 (aux_sym_7328 B r) (fun e => v e) (aux_decl_368 p) Δ) : B.D.pm B.D.y₀ *ᵥ aux_sym_1112 Δ = aux_sym_1112 Δ ∧ Δ ∈ AuxNs6218.aux_decl_380 (aux_sym_179 (𝔭, U) p) p := by
  have aux_sym_6170 := aux_sym_8411.aux_lem_13982 hU
  obtain ⟨-, -, -, -, -, -, s1, -, s2⟩ := b.aux_sym_10256 _ U _ aux_sym_6170
  have t := fun Δ => mem_of_complex_lem_93 b ν hp (Δ := Δ) (N := N) (d := fun e => v e) (aux_sym_8411.aux_eq_lem_3764 b.aut hU.1 ((s2 N _ pj _ hU.1).2 aux_sym_6170))
    (aux_sym_8411.aux_eq_zero_lem_77 pj aux_sym_6170 hU.2.2)
  refine ⟨((iff_of_linear_map_complex_lem Δ).1 (t Δ h)).2.1, (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).ge (t Δ h)⟩
  · rintro Δ ⟨β, rfl, m, u⟩
    exact t Δ (of_complex_deriv_lem_9 u (m.mono fun s m => ⟨β s, ⟨m.1.1, ((B.aux_sym_10405.2.1 _ _).1 m.2.1).2⟩, fun e => v e,
      (s2 N _ pj _ m.2.1).2 ((b.aux_sym_5791 _ U _ aux_sym_6170).1 _ m.2).1, rfl⟩))
  refine (aux_sym_8621 ((B.E.pm (B.aux_decl_311 p)).mulVecLin ∘ₗ aux_sym_8261 n) (A := B.E.slice U (B.aux_decl_311 p)) (B := AuxNs6218.aux_decl_380 (aux_sym_179 (𝔭, ⊥) p) p)
    fun Δ m => ⟨⟨aux_sym_8411.aux_mem_lem_2765 pj ((iff_of_linear_map_complex_lem Δ).1 m).2.2, _, rfl⟩, fun e => ?_⟩).trans_eq ?_
  · change B.E.pm (aux_sym_5035 B.e _ _) *ᵥ aux_sym_5035 B.e (n (aux_sym_2832.aux_sym_358 (aux_sym_341 Δ))) (aux_sym_1112 Δ) = 0 at e
    rw [complex_eq_lem_566 B.aux_sym_10405, aux_eq_lem_2886, ← aux_eq_zero_lem_1992 (e := B.e), aux_iff_lem_1301] at e
    obtain ⟨aux_sym_4960, aux_sym_10448, -⟩ := (iff_of_linear_map_complex_lem Δ).1 m
    have e1 : linearMapComplexDef_44 (aux_sym_341 Δ) = 0 := ν.inj _ hp.1.2 _ (aux_sym_4960.submatrix _) e.1
    have e2 : aux_sym_1112 Δ = 0 := eq_zero_of_mulVec_eq_zero (((b.ch _).1 _ aux_sym_3129).2 _ hp.2).2.2.1 (by
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (B.D.pm B.D.y₀), one_mulVec, aux_sym_10448, e.2,
        sub_self, mulVec_zero, add_zero])
    have aux_sym_7858 : ∀ s : ℂ, aux_sym_2832.aux_sym_358 (p.1 + s • aux_sym_341 Δ) = aux_sym_2832.aux_sym_358 p.1 := fun s => show linearMapComplexDef_44 _ = linearMapComplexDef_44 _ by
      rw [map_add, map_smul, e1, smul_zero, add_zero]
    refine Submodule.subset_span ⟨fun s => (p.1 + s • aux_sym_341 Δ, p.2), by simp, Eventually.of_forall fun s =>
      ⟨h3.ge ⟨hp.1.1.add (aux_sym_4960.smul s), (aux_sym_7858 s).symm.subst (motive := (· ∈ aux_sym_9078.aux_sym_5808 g)) hp.1.2⟩, ?_⟩,
      (aux_sym_215 (aux_decl_368 p) Δ).congr_of_eventuallyEq (Eventually.of_forall fun s => funext (Sum.rec (fun _ => rfl) fun i => ?_))⟩
    · simp only [aux_decl_311, aux_sym_7858]
      exact ⟨hU.1, by rw [sub_self]; exact zero_mem _⟩
    · change aux_decl_368 p (.inr i) = aux_decl_368 p (.inr i) + s * aux_sym_1112 Δ i
      rw [e2, Pi.zero_apply, mul_zero, add_zero]
  · refine Eq.trans ?_ (aux_sym_1247 g r B (𝔭, U) p ⟨h2, aux_sym_6170⟩).2.1.symm
    rw [(aux_sym_1247 g r B (𝔭, ⊥) p ⟨h2, aux_sym_122.aux_lem_18342 hU.1⟩).2.1, s1, aux_sym_5355, aux_sym_5355, bot_inf_eq, (inf_eq_left (a := U)).2, AuxStruct54.aux_sym_5355.eq_1 B.E ⊥,
      show aux_sym_4713 (⊥ : aux_sym_5898 B.E.n) = ⊥ from Submodule.span_eq_bot.2 (Set.forall_mem_image.2 fun x (e : x = 0) => by
        rw [e]; exact funext fun _ => Rat.cast_zero), bot_inf_eq, finrank_bot]
    · rfl
    exact fun x _ => Submodule.subset_span ⟨aux_sym_2832.aux_sym_241 0 _ 0 0, (h1 _).2 ((((a.l.aux_sym_1008 g r).2.1 ℚ _ 0).2 ⟨_, 0, 0, (B.aux_sym_10830.2.1 _).2 ⟨_, rfl⟩,
      isSymm_zero, rfl⟩).imp_right fun u => ⟨_, u⟩), ((a.l.aux_sym_1008 g r).1 ℚ 0 0 0 _ 0 0 0 0 0).2.2.1⟩
end

include a in
theorem aux_mem_lem_1722 {𝔩 : aux_sym_9078.Lie (g + r)} (h1 : aux_sym_2832.aux_sym_5787 𝔩 p.1) (h2 : aux_sym_341 Δ ∈ aux_sym_2832.aux_sym_5617 𝔩 p.1) (h3 : B.D.pm B.D.y₀ *ᵥ aux_sym_1112 Δ = aux_sym_1112 Δ) :
    Δ ∈ AuxNs6218.aux_decl_380 (aux_sym_179 (𝔩, ⊤) p) p := by
  obtain ⟨Ω, Φ, Ξ, ⟨aux_sym_9003, -, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩, aux_sym_5420, -, -, ta, -⟩ := a.l.fld_1393 g r 𝔩 _ h1
  obtain ⟨w, hw⟩ := ((ta 0 aux_sym_6212).2 _).1 (aux_sym_2337.symm ▸ h2)
  obtain ⟨c1, -, -, c2⟩ := ((b.ch _).1 _ aux_sym_3129).2 _ hp.2
  have aux_sym_9551 : ∀ y ∈ B.D.X, aux_sym_283 (B.D.e2 (B.D.co B.D.y₀ y)) B.D.y₀ = y := fun y m =>
    AuxNs1064.aux_sym_10726 b.aut aux_sym_3129 (aux_sym_8411.aux_sym_7565 b.ch b.aut aux_sym_3129 m).2.1 (aux_sym_8411.aux_sym_7565 b.ch b.aut aux_sym_3129 m).2.2
  have l1 := aux_sym_215 (B.D.co B.D.y₀ p.2) (aux_sym_1112 Δ)
  have aux_sym_1247 := aux_sym_215 0 w
  have e1 : ∀ᶠ s : ℂ in 𝓝 0, B.D.co B.D.y₀ p.2 + s • aux_sym_1112 Δ ∈ B.D.co B.D.y₀ '' B.D.X := (tendsto_nhdsWithin_iff.2
    ⟨by simpa using l1.continuousAt.tendsto, Eventually.of_forall fun s => by
      rw [Set.mem_setOf_eq, mulVec_add, mulVec_smul, c1, h3]⟩).eventually (c2 _ self_mem_nhdsWithin)
  have e2 : ∀ᶠ s : ℂ in 𝓝 0, 0 + s • w ∈ Ω := aux_sym_1247.continuousAt.eventually_mem (aux_sym_9003.mem_nhds (by simpa using aux_sym_6212))
  have d1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (aux_sym_5904.aux_sym_5420 (x := 0) (A := Φ) fun i j => aux_sym_5420 i j 0 aux_sym_6212).differentiableAt.hasFDerivAt
    aux_sym_1247 (by simp)
  refine Submodule.subset_span ⟨fun s => (Φ (0 + s • w), aux_sym_283 (B.D.e2 (B.D.co B.D.y₀ p.2 + s • aux_sym_1112 Δ)) B.D.y₀),
    by simp only [zero_smul, add_zero, aux_sym_2337, aux_sym_9551 _ hp.2], ?_, hasDerivAt_pi.2 (Sum.rec (fun i => ?_) (hasDerivAt_pi.1
      (l1.congr_of_eventuallyEq (e1.mono fun s ⟨y, m, e⟩ => show B.D.co _ (aux_sym_283 _ _) = _ by simp only [← e, aux_sym_9551 y m]))))⟩
  · filter_upwards [e1, e2] with s ⟨y, m, e⟩ u
    have := aux_sym_4882.le ⟨_, u, rfl⟩
    exact ⟨this, aux_lem_4089 ⟨this.1, by rwa [← e, aux_sym_9551 y m]⟩, L.aux_lem_29828⟩
  · rw [show Δ (.inl i) = _ from congrFun (congrFun hw i.1) i.2]
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i.1) i.2

omit hp in
include a in
theorem complex_dist_mem_lem_11 (l1 : finrankDef_40) (aux_sym_1247 : convexMvpolyDetDef) {l : B.L r} {Y v} (h : AuxStruct249 l Y v) (hp : aux_sym_7570 l p) {x : ℂ → B.P r} {d : ℂ → aux_sym_6119 B r → ℂ}
    (h1 : AuxNs4853 x) (h2 : aux_sym_8435 d) (h3 : d 0 = fun e => (v e : ℂ)) (h4 : mvpolyComplexDistDef_12 1 d) (h5 : ∀ t ∈ ball (0 : ℂ) 1, aux_sym_3505 (aux_decl_1005 l p) (d t) (x t)) :
    x 0 ∈ aux_sym_179 l p ∧ ∀ k, aux_sym_5787 k (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ aux_sym_179 k (x 0)) → mvpolyComplexDistDef_12 (1 + aux_sym_5355 (k ⊓ l) (x 0)) fun t => aux_decl_368 (x t) := by
  have hx : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h1.1.2 t m, h1.2.2.1 t m⟩
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have ad := (aux_iff_lem_1993 a b h hp (hx 0 z0)).1 (h3 ▸ h5 0 z0)
  have aux_sym_1545 := (((l1 g r B).2 l _).1 ad).1
  refine ⟨((((l1 g r B).2 l p).1 hp).2 _).2 ad, fun k aux_sym_5336 aux_sym_5555 => ?_⟩
  obtain ⟨-, -, aux_sym_7635, 𝒬, aux_sym_1323, aux_sym_1492⟩ := aux_sym_1247 g r B k _ aux_sym_5336
  rw [← (aux_sym_1247 g r B _ _ ((((l1 g r B).2 k _).2 aux_sym_5336).2.2.2 l aux_sym_1545).1).2.1, aux_sym_7635 l aux_sym_1545]
  refine finrank_complex_of_submodule_lem a.G.f.fld_993 h2 (Sum.rec h1.1.1 h1.2.1) h4 (S := {u | ∃ t ∈ ball (0 : ℂ) 1, u = Sum.elim (d t) (aux_decl_368 (x t))})
    (fun t m => ⟨t, m, rfl⟩) fun Δ u => ⟨aux_sym_1492 Δ fun P m => u _ (eval_mem_of_mvpoly_complex_lem_2 aux_lem_8268 P) ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact aux_sym_1323 P m _ (aux_sym_5555 t ht)
  obtain ⟨n, ν⟩ := aux_sym_344 B.aux_sym_10830
  obtain ⟨N, pj⟩ := h.pj
  obtain ⟨𝔭, p1, p2⟩ := (a.l.fld_1691 g r).2.1
  have aux_sym_838 := (((a.l.fld_1691 g r).2.2 _ ad.1.1).2.2.1 _ (p2 _ ad.1.1).1).1
  rw [h3] at u
  obtain ⟨s1, s2⟩ := aux_eq_lem_613 a b ν (hx 0 z0) aux_sym_1247 pj ad.2 p1 aux_sym_838 (p2 _ ad.1.1).2.1 fun f m z => u f m (by
    rintro _ ⟨t, ht, rfl⟩
    exact z _ ⟨_, hx t ht, _, (h5 t ht).2, rfl⟩)
  rw [show l = (l.1, ⊤) ⊓ (𝔭, l.2) from Prod.ext (inf_eq_left.2 fun A m => (p1 A).2 (ad.1.2.1 A m)).symm (top_inf_eq _).symm,
    (aux_sym_1247 g r B (l.1, ⊤) _ ⟨aux_sym_1545.1, ad.2.1, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩).2.2.1 (𝔭, l.2) ⟨aux_sym_838, aux_sym_1545.2⟩]
  refine ⟨aux_mem_lem_1722 a b (hx 0 z0) aux_sym_1545.1 (aux_sym_2832.N.submodule_complex_le_lem_5 _ _ ?_) s1, s2⟩
  obtain ⟨L, _, R, hR⟩ := aux_sym_2832.N.aux_decl_135 a.k (g + r) (aux_decl_1005 l p).1 (aux_decl_1005 l p).2 (aux_sym_9078.aux_sym_6975 (g + r) × aux_sym_9078.aux_sym_6975 (g + r))
  obtain ⟨aux_sym_5336, -, aux_sym_5555, aux_sym_3657⟩ := (a.l.fld_315 g r).1 _ _ ad.1
  have q : aux_sym_9621 (mvpolySubalgebraComplexDef_4 (aux_sym_6119 B r ⊕ (aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n))) fun u => Sum.elim (fun e => u (.inl (.inl e))) fun e =>
      u (.inr (.inl e)) := by
    rintro (e | e)
    exacts [aux_mem_lem_1990 (Sum.inl (Sum.inl e)), aux_mem_lem_1990 (Sum.inr (Sum.inl e))]
  have := (hR (fun e => v (.inl e)) (x 0).1).2
  rw [h.sp] at this
  replace := this (le_antisymm ((((a.l.fld_315 g r).1 _ _ hp.1).1 _ ad.1.1).1 ad.1).1 ((aux_sym_5336 _ hp.1.1).1 hp.1).1) (aux_sym_341 Δ)
    (fun i => u _ (eval_mem_of_mvpoly_complex_lem_2 q (R i)) (by
      rintro _ ⟨t, ht, rfl⟩
      exact (hR (fun e => d t (.inl e)) (x t).1).1.2 (h5 t ht).1 i)) _ ad.1.2.2 aux_sym_5555
  rwa [aux_sym_3657, Submodule.smul_mem_iff _ (by simp)] at this
end AuxNs1671.N
