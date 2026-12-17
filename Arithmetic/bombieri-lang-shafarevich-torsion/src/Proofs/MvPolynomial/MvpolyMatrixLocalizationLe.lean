import Proofs.Scheme.SchemeMvpolyRingHom2
import Proofs.MvPolynomial.MvpolyMatrixSubmodule26
import Proofs.MvPolynomial.MvpolyMatrixFinrank13

namespace aux_sym_2950.T

open CategoryTheory AlgebraicGeometry Matrix AuxNs1944 AuxNs2092.K aux_sym_1701 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {B : AuxNs4256 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AuxNs372.aux_sym_3628 B (e.comp (algebraMap M aux_sym_4014))} {σ : RingAut ℂ}
section
open Filter Topology AuxNs372 aux_sym_1701.aux_sym_328
variable {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
  (hu : AuxNs372.RingHomComplexDerivStruct (σ := i) t u)
include hu

theorem frequently_nhds_le_of_complex_lem_2 {O : B.X.left.Opens} (hO : (O : Set B.X.left).Nonempty) (z : Fin g → ℂ) :
    ∃ᶠ w in 𝓝 z, ⊤ ≤ (u w).aux_decl_92 ⁻¹ᵁ O := by
  by_contra k
  have op : IsOpen {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).aux_decl_92 ⁻¹ᵁ O} := isOpen_setOfPred_eventually_nhds
  have cl : IsClosed {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).aux_decl_92 ⁻¹ᵁ O} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨W, hW, aux_sym_3055, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
      (x := (u x).aux_decl_92 default) trivial
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (hu.aux_sym_5811 W 0).1 x (aux_sym_85.2 aux_sym_3055)
    obtain ⟨y, aux_sym_2778, y2⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self ε0)
    refine Eventually.mono (Metric.ball_mem_nhds x ε0) fun v aux_sym_6589 c => ?_
    obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le ⟨_, aux_sym_85.1 c⟩ (aux_sym_85.1 (hε aux_sym_6589))
    refine (aux_lem_19921 (hε aux_sym_6589) s).1 (aux_sym_85.2 s2) ((MvpolyComplexNs4.aux_sym_5950 Metric.isOpen_ball
      ((hu.aux_sym_5811 W s).2.mono hε)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected aux_sym_2778 ?_ aux_sym_6589)
    filter_upwards [y2, Metric.isOpen_ball.mem_nhds aux_sym_2778] with w a b
    exact by_contra fun e => a fun q hq => s1 ((aux_lem_19921 (hε b) s).2 e hq)
  have := (IsClopen.eq_univ ⟨cl, op⟩ ⟨z, not_frequently.1 k⟩).ge
  obtain ⟨_, ⟨P, rfl⟩, p⟩ := aux_decl_413 i B.X Set.univ O isClosed_univ O.2 (by simpa using hO)
  obtain ⟨w, hw⟩ := hu.surj (Additive.ofMul P)
  refine Eventually.self_of_nhds (this (Set.mem_univ w)) (aux_sym_85.2 ?_)
  rw [hw]
  exact (p ⟨_, rfl⟩).2

theorem complex_deriv_ne_zero_lem (x : Fin g → ℂ) : ∃ (V : Set (Fin g → ℂ)) (b : (Fin g → ℂ) → ℂ)
    (p : (Fin g → ℂ) → Fin g → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ U ∧ p z = b z • fun k => AuxNs372.ev (u z).aux_decl_92 U (t k) := by
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  obtain ⟨W, hW, aux_sym_3055, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
    (x := (u x).aux_decl_92 default) trivial
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := nonempty_preirreducible_inter W.2 U.2 ⟨_, aux_sym_3055⟩ ⟨_, aux_sym_85.1 hu.mem⟩
  obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le (V := U) ⟨q, aux_sym_1492⟩ aux_sym_1323
  have := hW.isLocalization_basicOpen s
  choose n p hp using fun k => IsLocalization.Away.surj s
    (B.X.left.presheaf.map (homOfLE s1).op (t k))
  have o := (hu.aux_sym_5811 W 0).1
  refine ⟨_, fun z => AuxNs372.ev (u z).aux_decl_92 W s ^ (∑ k, n k + 1), fun z k => AuxNs372.ev (u z).aux_decl_92 W (p k) *
    AuxNs372.ev (u z).aux_decl_92 W s ^ (∑ k, n k + 1 - n k), o, aux_sym_85.2 aux_sym_3055, (hu.aux_sym_5811 W s).2.pow _,
    differentiableOn_pi.2 fun k => (hu.aux_sym_5811 W _).2.mul ((hu.aux_sym_5811 W s).2.pow _), fun z hz =>
      (frequently_nhds_le_of_complex_lem_2 hu ⟨q, s2⟩ z).mono fun w hw => pow_ne_zero _
        ((aux_lem_19921 (fun a ha => B.X.left.basicOpen_le s (hw ha)) s).1 hw), fun z hz h0 => ?_⟩
  have h1 := (aux_lem_19921 hz s).2 (ne_zero_pow (Nat.succ_ne_zero _) h0)
  refine ⟨fun a ha => s1 (h1 ha), funext fun k => ?_⟩
  have := congrArg (schemeDef_287 _ h1) (hp k)
  rw [map_mul, map_pow, ← aux_sym_4299, ← aux_sym_4299, ← aux_sym_4299, aux_lem_14378 s1 h1] at this
  erw [aux_lem_14378 (B.X.left.basicOpen_le s) h1, aux_lem_14378 (B.X.left.basicOpen_le s) h1] at this
  beta_reduce
  rw [← this, mul_assoc, ← pow_add, Nat.add_sub_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)).trans (Nat.le_succ _)), mul_comm]
  rfl

end

theorem mvpoly_complex_ne_zero_of_ring_hom_lem {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
    (hu : AuxNs372.RingHomComplexDerivStruct (σ := i) t u) (k : AuxNs420 Λ) (h₁ : Λ ≤ u.ker) {y : (Fin g → ℂ) → Fin 2 → ℂ}
    (hy : Differentiable ℂ y) (h₂ : ∀ l ∈ Λ, ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
      ∀ z, y (z + l) = c z • y z) : ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q ≠ 0 ∧ ∀ z,
      ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ U → y z 0 ≠ 0 → MvPolynomial.eval
        (fun o => o.elim (y z 1 / y z 0) fun i => AuxNs372.ev (u z).aux_decl_92 U (t i)) Q = 0 := by
  have : DiscreteTopology Λ.toIntSubmodule := k.1
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨k.2⟩
  let b := Module.Free.chooseBasis ℤ Λ.toIntSubmodule
  refine MvpolyMatrixNs31.aux_sym_601.aux_sym_242 (A := {z | ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ U})
    (D := closure (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ _))) (Λ := Λ)
    (τ := fun z k => AuxNs372.ev (u z).aux_decl_92 U (t k))
    ⟨(hu.aux_sym_5811 U 0).1, (ZSpan.fundamentalDomain_isBounded _).isCompact_closure,
      differentiableOn_pi.2 fun k => (hu.aux_sym_5811 U _).2, hy, fun z => ?_, fun l hl => ?_, complex_deriv_ne_zero_lem hu⟩
    (by simp)
  · refine ⟨_, ?_, subset_closure (ZSpan.fract_mem_fundamentalDomain (b.ofZLatticeBasis ℝ _) z)⟩
    exact (b.ofZLatticeBasis_span ℝ).le (ZSpan.floor (b.ofZLatticeBasis ℝ _) z).2
  · obtain ⟨c, c1, c2⟩ := h₂ l hl
    refine ⟨c, c1, fun z => ?_⟩
    have e : u (z + l) = u z := by rw [map_add, h₁ hl, add_zero]
    exact ⟨by simp only [Set.mem_ofPred_eq, e], by simp only [e], c2 z⟩

end aux_sym_2950.T
