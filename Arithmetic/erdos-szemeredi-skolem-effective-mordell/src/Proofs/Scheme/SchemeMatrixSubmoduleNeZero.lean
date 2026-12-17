import Proofs.General.AuxModule4
import Proofs.Scheme.SchemeNumberFieldAlgHom
import Proofs.MvPolynomial.MvpolyPolyRingHom37
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationNonempty
import Proofs.MvPolynomial.MvpolyRingHomComplexEq3
import Proofs.NumberField.NumberFieldRingHomComplex
import Proofs.Matrix.MatrixFilter
import Proofs.Scheme.SchemeRingHomAlgHomEq2
import Proofs.Scheme.SchemeMatrixSubmoduleEq
import Proofs.Scheme.SchemeMvpolyPolyLe
import Proofs.MvPolynomial.MvpolyComplexAnalytic4
import Proofs.Measure.MeasureIntegralFinrank2

namespace aux_sym_3715.B.G

open AuxNs1944 AuxNs372 Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : AuxStruct297} {A : AuxNs4256 K} {σ : K →+* ℂ} {V : A.X.left.Opens}

open AuxNs3187 aux_sym_5868 in
theorem complex_analytic_ne_zero_lem_11 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ aux_sym_3628 A σ} (k : RingHomComplexDerivStruct t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).aux_decl_92 ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ V ∧ p z = q z * ev (u z).aux_decl_92 V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).aux_decl_92 (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := le_of_scheme_lem_70 (S := R) θ
  obtain ⟨r, aux_sym_6612, hr⟩ := Metric.isOpen_iff.1 (k.aux_sym_5811 U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) := ⟨(aux_lem_93 (R := R) θ (u a).aux_decl_92 (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self aux_sym_6612) (Set.mem_univ x)))).choose⟩
  choose! Z aux_sym_5944 using fun z (m : z ∈ Metric.ball a r) => aux_lem_93 (R := R) θ (u z).aux_decl_92 (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have aux_sym_5420 : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((AuxNs2092.K.complex_of_deriv_lem_4 (k.aux_sym_5811 U s').1 (k.aux_sym_5811 U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [aux_sym_5944 z m]
        exact (aux_lem_29786 h₁ _).2 s'
  refine ⟨r, aux_sym_6612, fun b m v => ?_⟩
  obtain ⟨f, g, aux_sym_1305, e⟩ := aux_lem_12325 (S := R) θ (z₀ := Z b) (aux_sym_5944 b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨aux_sym_5420 g z n, aux_sym_5420 f z n, fun q => aux_sym_1305
    ((aux_sym_5420 f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [aux_sym_5944 z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem of_complex_lem_789 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ aux_sym_3628 A σ} (k : RingHomComplexDerivStruct t u)
    (s : Γ(A.X.left, V)) : aux_sym_3604 fun z => ev (u z).aux_decl_92 V s := by
  choose r aux_sym_6612 h using complex_analytic_ne_zero_lem_11 k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a), ⊤ ≤ (u b).aux_decl_92 ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (aux_sym_6612 a))
  have c : closure {z | ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ V} = Set.univ := IsClopen.eq_univ ⟨isClosed_closure,
    Metric.isOpen_iff.2 fun a m => ⟨r a, aux_sym_6612 a, fun z q => by
      obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := n a m
      obtain ⟨f, g, e⟩ := h a b aux_sym_8407 aux_sym_6691
      refine mem_closure_iff_frequently.2 (((e z q).2.2.1.and_eventually
        (Metric.isOpen_ball.mem_nhds q)).mono fun w v => ((e w v.2).2.2.2 v.1).1)⟩⟩
    ⟨0, subset_closure k.mem⟩
  intro a
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := n a (c.ge trivial)
  obtain ⟨f, g, e⟩ := h a b aux_sym_8407 aux_sym_6691
  have := e a (Metric.mem_ball_self (aux_sym_6612 a))
  exact ⟨f, g, this.1, this.2.1, this.2.2.1, mem_of_superset (Metric.ball_mem_nhds a (aux_sym_6612 a))
    fun w v q => ((e w v).2.2.2 q).2⟩

theorem compact_mem_of_submodule_norm_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end aux_sym_3715.B.G
