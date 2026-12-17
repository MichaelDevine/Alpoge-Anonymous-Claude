import Proofs.General.AuxModule4
import Proofs.Scheme.SchemeNumberFieldAlgHom
import Proofs.MvPolynomial.MvpolyPolyRingHom37
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationNonempty
import Proofs.MvPolynomial.MvpolyRingHomComplexEq3
import Proofs.NumberField.NumberFieldRingHomComplex
import Proofs.Matrix.MatrixFilter
import Proofs.Scheme.SchemeRingHomAlgHomEq2
import Proofs.Matrix.MatrixRingHomComplexEq2
import Proofs.MvPolynomial.MvpolyMatrixDetDefs
import Proofs.Scheme.SchemeNumberFieldRingHomEq
import Proofs.Scheme.SchemeRingHomAlgHom5
import Proofs.NumberField.NumberFieldSubmoduleRingHomDefs
import Proofs.Polynomial.PolyMatrixComplexDefs

namespace aux_sym_4240.aux_sym_4831

open aux_sym_3715
open AuxNs1944 AuxNs372 Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem eq_of_ring_hom_lem_227 {K : AuxStruct297} {A : AuxNs4256 K} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : aux_sym_3628 A i) :
    aux_sym_3628.map A ψ' h' (aux_sym_3628.map A ψ h P) = aux_sym_3628.map A χ h'' P := by
  subst w
  apply aux_sym_3628.ext
  show CategoryTheory.CategoryStruct.comp (schemeRingHomDef_27 ψ')
    (CategoryTheory.CategoryStruct.comp (schemeRingHomDef_27 ψ) P.aux_decl_92) = _
  rw [← CategoryTheory.Category.assoc, AuxNs335.aux_eq_lem_7905]
  rfl

variable {K : AuxStruct297} {A : AuxNs4256 K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits AuxNs3187 AuxNs774 TensorProduct aux_sym_5868
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem matrix_ring_hom_eq_lem_3 {F : AuxStruct297} {B : AuxNs4256 F} {φ : AuxNs372.AuxStruct92 A →+ AuxNs372.AuxStruct92 B} (h : AuxNs6412 φ) (a : AuxStruct121 A) (b : AuxStruct121 B) :
    ∃ J : Matrix (Fin (dim B)) (Fin (dim A)) aux_sym_4014, ∀ (e : aux_sym_4014 →+* ℂ) σ σ' (p : e.comp (algebraMap K aux_sym_4014) = σ)
      (p' : e.comp (algebraMap F aux_sym_4014) = σ') (u : _ →+ aux_sym_3628 A σ) (v : _ →+ aux_sym_3628 B σ'), RingHomComplexDerivStruct a.t u → RingHomComplexDerivStruct b.t v →
        ∀ z, aux_sym_6736.ext h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := aux_nonempty_lem_23 A
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : aux_sym_4014 →+* ℂ := (IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, h_step_22970⟩ := a.exp (e₀.comp (algebraMap K aux_sym_4014))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F aux_sym_4014))
  obtain ⟨c, hc⟩ := C.aux_sym_211 (C.aux_iff_lem_37.1 (u₀.map_zero ▸ h_step_22970.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] aux_sym_4014)) ⟶ aux_sym_6736.aux_sym_2528 A := pullback.lift
    (aux_sym_251 (includeLeft (R := K) (S := K) (B := aux_sym_4014)).toRingHom ≫ aux_sym_4565 C.θ)
    (aux_sym_251 (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show aux_sym_4565 C.θ ≫ A.X.hom = aux_sym_251 (algebraMap K C.S) from Over.w C.θ,
        ← eq_of_ring_hom_lem_362, ← eq_of_ring_hom_lem_362]
      exact congrArg aux_sym_251 (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : aux_sym_4014 →+* Ω) (P : aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014)))
      (w : C.S ⊗[K] aux_sym_4014 →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) → (∀ q, w (1 ⊗ₜ q) = e q) →
      P.aux_decl_92 = aux_sym_251 z ≫ aux_sym_4565 C.θ → (aux_sym_6736.ext h e rfl rfl P).aux_decl_92 = aux_sym_251 w ≫ j ≫ aux_sym_6736.aux_decl_92 h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ aux_sym_6736.aux_decl_92 h) (pullback.hom_ext ?_ ?_)
    · rw [aux_sym_6736.eq_of_ring_hom_alg_hom_lem_6, Category.assoc, pullback.lift_fst, ← Category.assoc, ← eq_of_ring_hom_lem_362, h3]
      exact congrArg (aux_sym_251 · ≫ _) (RingHom.ext h1).symm
    · rw [aux_sym_6736.eq_of_ring_hom_alg_hom_lem_17, Category.assoc, pullback.lift_snd, ← eq_of_ring_hom_lem_362]
      exact congrArg aux_sym_251 (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (aux_sym_251 (productMap ((Algebra.ofId K aux_sym_4014).comp C.o) (AlgHom.id K aux_sym_4014)).toRingHom ≫
      j ≫ aux_sym_6736.aux_decl_92 h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id aux_sym_4014) 0 _ ((Algebra.ofId K aux_sym_4014).comp C.o).toRingHom (by simp) (by simp)
      (congrArg aux_sym_4565 C.aux_eq_lem_117), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (aux_sym_3628.map B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (aux_sym_251 e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    aux_decl_387 (alg_hom_lem_131 C.o fun a => mvpoly_alg_hom_of_ring_hom_lem_2 (n := dim A) C.o.toRingHom a 0) _ h0 (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K aux_sym_4014), ?_⟩
  rintro e _ _ rfl rfl u v hu aux_sym_6589 z
  obtain ⟨L, M, l1, aux_sym_1247, aux_sym_2187⟩ := hc _ _ u (aux_lem_1969 hu)
  obtain rfl := hu.deriv.unique aux_sym_1247
  obtain ⟨-, c2⟩ := aux_sym_9398 aux_sym_2187
  obtain ⟨Z, z0, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := C.ring_hom_alg_hom_eq_lem_27 (aux_lem_1969 hu)
  obtain ⟨Y, aux_sym_2778, y2⟩ : ∃ Y : _ → C.S ⊗[K] aux_sym_4014 →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K aux_sym_4014)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, aux_sym_7014 x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have h_step_28263 : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← aux_sym_2778, ← y2 x, ← map_mul]
    simp
  have aux_sym_9215 : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [h_step_28263] using (aux_sym_619 a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have aux_sym_3129 : Y 0 = e.comp (productMap ((Algebra.ofId K aux_sym_4014).comp C.o) (AlgHom.id K aux_sym_4014)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [h_step_28263, z0]
      | add a b h k => simp only [map_add, h, k]
  have h_step_20990 : ∀ᶠ x in 𝓝 0, (((aux_sym_6736.ext h e rfl rfl).comp u) x).aux_decl_92 = aux_sym_251 (Y x) ≫ j ≫ aux_sym_6736.aux_decl_92 h :=
    aux_sym_2634.mono fun x hx => key e _ _ _ (aux_sym_2778 x) (y2 x) hx
  have hw : aux_sym_8435 ((aux_sym_6736.ext h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := of_complex_lem_481 _ aux_sym_9215 (h_step_20990.self_of_nhds ▸ hs) s
    exact ⟨(aux_sym_5336.and h_step_20990).mono fun x hx => hx.2 ▸ hx.1,
      aux_sym_5555.congr_of_eventuallyEq (h_step_20990.mono fun x hx => congrArg (ev · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.aux_sym_5811 _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact aux_sym_6589.mem)).2.hasFDerivAt
  refine ((aux_sym_5868.aux_decl_21 aux_sym_6589).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i => ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.t l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (aux_sym_2634.mono fun x hx => by simp only [hx, C.aux_sym_4673])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (h_step_20990.mono fun x hx => congrArg (ev · b.U (b.t i)) hx), hc' i e _ Y aux_sym_3129 y2 aux_sym_9215, Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, aux_sym_2778, ← k, aux_sym_9612.t]

theorem aux_lem_11381 {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H] [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (d : AuxNs3923.auxDef_13567 u')
    {L : (I → ℂ) →ₗ[ℂ] I' → ℂ} (h : ∀ x, IsOfFinAddOrder (u x) → u' (L x) = 0) : L = 0 := by
  have k : ∀ l ∈ u.ker, L l = 0 := fun l m => by
    by_contra c
    have t : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ • L l) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (L l),
        .of_forall fun n => smul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero n)) c⟩
    obtain ⟨n, hn⟩ := (t.eventually d).exists
    rw [← map_smul] at hn
    refine hn (h _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n + 1, n.succ_pos, ?_⟩))
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ, smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ := Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end aux_sym_4240.aux_sym_4831
