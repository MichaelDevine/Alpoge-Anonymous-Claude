import Proofs.General.AuxLemmas912
import Proofs.Derivation.DerivationMvpolyLaurent
import Proofs.MvPolynomial.MvpolyLaurentSubmodule
import Proofs.LaurentSeries.LaurentSubmoduleLinIndep2

noncomputable section

open scoped LaurentSeries TensorProduct

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs495.MvpolyLaurentNs13
open AuxNs3968 AuxNs3968.AuxNs204 DerivationMvpolyNs17 AuxNs3968.AuxNs204.AuxNs3344.AuxNs433.LaurentSubmoduleNs

private theorem aux_lem_593 {R : Type} [CommRing R] {g : ℕ} {D : AuxStruct209 R g} (hD : D.AuxNs91) {L : Type}
    [Field L] (ψ : D.ring →+* L) :
    ∃ χ : (D.map (ψ.comp (algebraMap R D.ring))).ring →ₐ[L] L,
      ∀ x : D.ring, χ (ringHomDef_94 D (ψ.comp (algebraMap R D.ring)) x) = ψ x := by
  set ρ : R →+* L := ψ.comp (algebraMap R D.ring) with hρ
  let _ : Algebra R L := ρ.toAlgebra
  let _ : Algebra R (D.map ρ).ring := ((algebraMap L (D.map ρ).ring).comp ρ).toAlgebra
  have : IsScalarTower R L (D.map ρ).ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : D.ring →ₐ[R] (D.map ρ).ring :=
    { ringHomDef_94 D ρ with
      commutes' := fun r => by
        apply Subtype.ext
        show (algebraMap R R⸨X⸩ r).map ρ = algebraMap L L⸨X⸩ (ρ r)
        rw [laurent_alg_hom_eq_lem_28, BaseChange.eq_of_ring_hom_lem_282, laurent_alg_hom_eq_lem_28] }
  let e₀ : L ⊗[R] D.ring →ₐ[L] (D.map ρ).ring :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) φ fun _ _ => Commute.all _ _
  let aux_sym_1120 := Algebra.TensorProduct.basis L (aux_decl_210 hD)
  have aux_sym_6589 : ∀ i, e₀ (aux_sym_1120 i) = ⟨(D.map ρ).f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := fun i => by
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul, aux_eq_lem_239]
    rfl
  have hli : LinearIndependent L fun i => e₀ (aux_sym_1120 i) := by
    have h := lin_indep_lem_32 (BaseChange.of_ring_hom_lem_37 ρ hD)
    have heq : (fun i : {l : ℕ // l ∉ D.aux_sym_7455} => e₀ (aux_sym_1120 i)) = auxDef_257 (D.map ρ) :=
      funext fun i => by rw [aux_sym_6589]; rfl
    rw [heq]
    exact h
  have hinj : Function.Injective e₀ := by
    have heq : e₀.toLinearMap = (Finsupp.linearCombination L fun i => e₀ (aux_sym_1120 i)) ∘ₗ aux_sym_1120.repr.toLinearMap :=
      aux_sym_1120.ext fun i => by simp
    have h2 : Function.Injective ((Finsupp.linearCombination L fun i => e₀ (aux_sym_1120 i)) ∘ₗ aux_sym_1120.repr.toLinearMap) :=
      (show Function.Injective (Finsupp.linearCombination L fun i => e₀ (aux_sym_1120 i)) from hli).comp
        aux_sym_1120.repr.injective
    rw [← heq] at h2
    exact h2
  have hsurj : Function.Surjective e₀ := by
    intro w
    have hle : (D.map ρ).ring ≤ e₀.range.map (D.map ρ).ring.val := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact ⟨φ ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩,
        ⟨1 ⊗ₜ ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, by simp [e₀]⟩, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hle w.2
    exact ⟨t, Subtype.ext ht⟩
  let e := AlgEquiv.ofBijective e₀ ⟨hinj, hsurj⟩
  let h_step_49390 : D.ring →ₐ[R] L := { ψ with commutes' := fun _ => rfl }
  let μ : L ⊗[R] D.ring →ₐ[L] L := Algebra.TensorProduct.lift (Algebra.ofId L L) h_step_49390 fun _ _ => Commute.all _ _
  refine ⟨μ.comp e.symm.toAlgHom, fun x => ?_⟩
  have hx : ringHomDef_94 D ρ x = e (1 ⊗ₜ x) := by
    show ringHomDef_94 D ρ x = e₀ (1 ⊗ₜ x)
    simp [e₀, φ]
  rw [AlgHom.comp_apply, hx]
  simp [μ, h_step_49390]

private theorem mvpoly_aeval_eq_of_ring_hom_lem_10 {R A L : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing L]
    (ψ : A →+* L) (v : Fin 2 → A) (Q : MvPolynomial (Fin 2) R) :
    ψ (MvPolynomial.aeval v Q) = MvPolynomial.eval (ψ ∘ v) (MvPolynomial.map (ψ.comp (algebraMap R A)) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aux_ne_zero_lem_11 (hC : AuxNs66) {R : Type} [CommRing R] {g : ℕ} {D : AuxStruct209 R g}
    (hD : D.AuxNs91) (hg : 0 < g) (hs : IsUnit (small g : R)) (hdisc : D.AuxNs1743 fun _ : Unit => (1 : R))
    (F : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) → (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) →
      MvPolynomial (Fin 2) R)
    (hF : ∀ t u, auxDef_10224 (4 * g + 1) (4 * g) (laurentSumDef D t) (aux_decl_601 D u) (F t u))
    {L : Type} [Field L] [IsAlgClosed L] (ψ : D.ring →+* L) :
    ∃ t u, ψ (MvPolynomial.aeval ![(⟨laurentSumDef D t, aux_mem_lem_564 t⟩ : D.ring), ⟨aux_decl_601 D u, aux_mem_lem_1728 u⟩]
        (MvPolynomial.pderiv 1 (F t u))) ≠ 0 := by
  have hunit : ∀ k : ℕ, 0 < k → k ≤ (4 * g + 2) ^ 4 → IsUnit (k : R) := by
    intro k hk h_step_47642
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk h_step_47642
    have h : IsUnit ((small g : ℕ) : R) := hs
    rw [small, hc, Nat.cast_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have h_step_26496 : 4 * g + 1 ≤ (4 * g + 2) ^ 4 := by
    have : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have h_step_10567 : ∀ i j : Fin ((4 * g + 2) ^ 4 + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin ((4 * g + 2) ^ 4 + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      have h2 : IsUnit ((ψ.comp (algebraMap R D.ring)) ((j - i : ℕ) : R)) :=
        (hunit (j - i) (by omega) (by omega)).map _
      rw [map_natCast, Nat.cast_sub hij.le, heq, sub_self] at h2
      exact not_isUnit_zero h2
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have hF' : ∀ t u, auxDef_10224 (4 * g + 1) (4 * g) (laurentSumDef (D.map (ψ.comp (algebraMap R D.ring))) t)
      (aux_decl_601 (D.map (ψ.comp (algebraMap R D.ring))) u)
      (MvPolynomial.map (ψ.comp (algebraMap R D.ring)) (F t u)) := fun t u => by
    rw [← eq_of_ring_hom_lem_224, ← eq_of_ring_hom_lem_152]
    exact of_mvpoly_laurent_lem_8 _ (hF t u)
  have hnorm : IsIntegrallyClosed (D.map (ψ.comp (algebraMap R D.ring))).ring :=
    (hdisc L (ψ.comp (algebraMap R D.ring))).1 ⟨(), by simp⟩
  rw [MvpolyLaurentNs12.mvpoly_alg_hom_iff_lem_8 hC.aux_sym_10260 hC.aux_sym_3412
    (BaseChange.of_ring_hom_lem_37 _ hD) hg h_step_10567 h_step_26496 _ hF'] at hnorm
  obtain ⟨χ, hχ⟩ := aux_lem_593 hD ψ
  obtain ⟨t, u, htu⟩ := hnorm χ
  refine ⟨t, u, ?_⟩
  have hy : χ ⟨laurentSumDef (D.map (ψ.comp (algebraMap R D.ring))) t, aux_mem_lem_564 t⟩ = ψ ⟨laurentSumDef D t, aux_mem_lem_564 t⟩ := by
    rw [← hχ]
    congr 1
    exact Subtype.ext (eq_of_ring_hom_lem_224 _ D t).symm
  have hz : χ ⟨aux_decl_601 (D.map (ψ.comp (algebraMap R D.ring))) u, aux_mem_lem_1728 u⟩ = ψ ⟨aux_decl_601 D u, aux_mem_lem_1728 u⟩ := by
    rw [← hχ]
    congr 1
    exact Subtype.ext (eq_of_ring_hom_lem_152 _ D u).symm
  rw [hy, hz, MvPolynomial.pderiv_map] at htu
  have aux_sym_6589 : ![ψ ⟨laurentSumDef D t, aux_mem_lem_564 t⟩, ψ ⟨aux_decl_601 D u, aux_mem_lem_1728 u⟩] =
      ψ ∘ ![(⟨laurentSumDef D t, aux_mem_lem_564 t⟩ : D.ring), ⟨aux_decl_601 D u, aux_mem_lem_1728 u⟩] := by
    funext i
    fin_cases i <;> rfl
  rwa [aux_sym_6589, ← mvpoly_aeval_eq_of_ring_hom_lem_10] at htu

theorem aux_eq_lem_81 (hC : AuxNs66) {R : Type} [CommRing R] {g : ℕ} {D : AuxStruct209 R g}
    (hD : D.AuxNs91) (hg : 0 < g) (hs : IsUnit (small g : R)) (hdisc : D.AuxNs1743 fun _ : Unit => (1 : R))
    (F : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) → (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) →
      MvPolynomial (Fin 2) R)
    (hF : ∀ t u, auxDef_10224 (4 * g + 1) (4 * g) (laurentSumDef D t) (aux_decl_601 D u) (F t u)) :
    Ideal.span (Set.range fun l : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) ×
        (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) =>
      MvPolynomial.aeval ![(⟨laurentSumDef D l.1, aux_mem_lem_564 l.1⟩ : D.ring), ⟨aux_decl_601 D l.2, aux_mem_lem_1728 l.2⟩]
        (MvPolynomial.pderiv 1 (F l.1 l.2))) = ⊤ := by
  by_contra htop
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
  let _ : Field (D.ring ⧸ m) := Ideal.Quotient.field m
  obtain ⟨t, u, htu⟩ := aux_ne_zero_lem_11 hC hD hg hs hdisc F hF
    ((algebraMap (D.ring ⧸ m) (AlgebraicClosure (D.ring ⧸ m))).comp (Ideal.Quotient.mk m))
  apply htu
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨(t, u), rfl⟩)),
    map_zero]

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs495.MvpolyLaurentNs13
