import Proofs.Scheme.SchemeMvpolyIdealEq2
import Proofs.Scheme.SchemeMvpolyPolyLe

namespace AuxNs372.aux_sym_5868

open AuxNs1944 Filter Topology CategoryTheory AlgebraicGeometry AuxNs3187 AuxNs774 MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem submodule_complex_le_of_ring_hom_lem_2 {F : Type} [Field F] {n : ℕ} {A : AuxNs4256 F} (C : aux_sym_9612 A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ aux_sym_3628 A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
        ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).aux_decl_92 ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => ev (u x).aux_decl_92 W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, aux_sym_5086⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = aux_sym_79 o ≫ C.θ := by rw [aux_sym_5086, aux_lem_11040, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := mvpoly_alg_hom_eq_lem_55 (n := n) o
  have aux_sym_3389 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have aux_sym_8407 : e₀.symm 0 = o := by rw [← aux_sym_3389, e₀.left_inv a1]
  obtain ⟨e, e1, e2, aux_sym_7858⟩ : ∃ e : OpenPartialHomeomorph (aux_sym_2887 F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (aux_sym_79 w ≫ C.θ) = e₀ w) ∧ ∀ x, e.symm x = aux_sym_79 (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (alg_hom_complex_of_scheme_lem_2 C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (alg_hom_complex_of_scheme_lem_2 C.θ), fun _ => rfl⟩
  have aux_sym_5420 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : aux_sym_2887 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      aux_sym_79 (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (aux_sym_79 (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z aux_sym_5944 h1
    obtain ⟨f, g, k, h0, -, h2⟩ := aux_decl_367 C.θ h (congrArg aux_sym_4565 (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((aux_sym_5944 (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div ((aux_sym_5944 f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))).congr ?_
    filter_upwards [(aux_sym_5944 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : AuxStruct170 e := ⟨e1, by rw [ho, e2, aux_sym_3389], by
    simp only [aux_sym_7858, of_alg_hom_complex_lem_2]
    refine aux_sym_5420 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← of_alg_hom_complex_lem_2, Prod.fst_zero, Prod.snd_zero, aux_sym_8407, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := aux_lem_371 (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := AuxNs774.aux_decl_21 A
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, ⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩, -⟩ := submodule_complex_eq_zero_of_compact_lem hc hd
  have aux_sym_6987 : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [aux_sym_5555]; exact (a3 a).differentiableAt)
      aux_sym_3657.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ aux_sym_4565 (u z).toMul ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ aux_sym_4565 (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => ev (aux_sym_4565 (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := aux_lem_5001 (u z).toMul
    have aux_sym_5830 : ∀ᶠ x in 𝓝 0, aux_sym_4565 (u (z + x)).toMul = aux_sym_251 (productMap w (e₀.symm (k x))).toRingHom ≫
        aux_sym_4565 ((aux_sym_79 includeLeft ≫ κ) * (aux_sym_79 includeRight ≫ C.θ)) := aux_sym_5336.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, aux_sym_7858, of_alg_hom_complex_lem_2]; rfl
    obtain ⟨aux_sym_1323, aux_sym_1492⟩ := of_complex_lem_481 (V := W) (Z := fun x => (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (aux_sym_6987 b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← aux_sym_5830.self_of_nhds, add_zero]; exact hz) s
    have aux_sym_3795 : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(aux_sym_3795.eventually (aux_sym_5830.and aux_sym_1323)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ aux_sym_1492)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((aux_sym_3795.eventually aux_sym_5830).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (ev · W s) hx
  exact ⟨u, u1, aux_sym_8753, aux_sym_10939, key⟩

end AuxNs372.aux_sym_5868
