import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.ComplexAnalytic.KMvpolyPolyStruct30
import Proofs.PolynomialRings.KPolynomialRingsEqPart2
import Proofs.MatrixLinear.WittSubspaceNs1056PolynomialRingsNe
set_option autoImplicit false

namespace CanonicalHeights.P
open ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K
theorem WittSubspaceNs1056.matrix_linear_prop_lem_2 {g : ℕ} {G J : Type} [AddCommGroup G] [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) (e : Q →+* ℂ) {f : ∀ j, (Fin g → ℂ) → ι j → ℂ} (d : ∀ j, Differentiable ℂ (f j)) (ne : ∀ z j, f j z ≠ 0)
    (combinatorics_graph_eq_lem_5482 : ∀ l ∈ Λ, ∀ z j, ∃ c : ℂ, f j (z + l) = c • f j z) (al : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∀ j, ∃ (c : ℂ) (w : ι j → Q), f j z = c • (e ∘ w)) :
    ∃ S : Finset (MvPolynomial (Σ j, ι j) MvpolyPolyStruct30), ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (PolynomialRingsNs1530 (e.comp (algebraMap MvpolyPolyStruct30 AlgebraicNumbers)) S P ↔ ∃ z ∈ (Set.univ : Set (Fin g → ℂ)), ∀ j, ∃ c : ℂ, P j = c • f j z) := by
  obtain ⟨n, Λ', F, le, T⟩ := B.matrix_linear_iff_of_submodule_lem_24
  obtain ⟨⟨C, cp, hC⟩, de⟩ := WittSubspaceNs1056.polynomial_rings_ne_zero_of_matrix_abs_lem B.polynomial_rings_ne_zero_of_matrix_abs_lem.2
  have matrix_linear_eq_lem_6810 : ∀ j, AnalyticOnNhd ℂ (f j) Set.univ := fun j => analytic_prop_of_diff_on_diff_lem_2 isOpen_univ (d j).differentiableOn
  have pr : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, F z = c • F w := fun z w m => (T.inj z w).2 (le m)
  have co : ComplexAnalyticNs (J := Unit) (ι := fun _ => Fin n) Set.univ fun _ => F := ⟨isOpen_univ, isPreconnected_univ, fun _ => analytic_prop_of_diff_on_diff_lem_2 isOpen_univ T.diff.differentiableOn, fun z _ _ => T.ne z,
    ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, fun _ => pr z w h.2⟩⟩, fun z _ t h => (h ()).elim fun c q => T.core_arithmetic_eq_lem_19028 z t c q⟩
  obtain ⟨S, hS⟩ := co.complex_analytic_iff_of_mvpoly_poly_lem_16 matrix_linear_eq_lem_6810 (fun z _ => ne z) ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, fun j => by
    have := combinatorics_graph_eq_lem_5482 _ h.2 w j
    rwa [add_sub_cancel] at this, fun _ => pr z w h.2⟩⟩
  exact PolynomialRingsNs1530.mvpoly_poly_exists_of_ideal_prime_lem matrix_linear_eq_lem_6810 (fun z _ => ne z) hS e (T := {z | ∃ n : ℕ, n ≠ 0 ∧ n • z ∈ Λ}) (Set.subset_univ _)
    (fun φ a h z _ => congrFun ((continuousOn_univ.1 a.continuousOn).ext_on de continuous_const h) z) fun z ⟨n, a, b⟩ => al z n a b

theorem WittSubspaceNs1056.conj {g : ℕ} {G J : Type} [AddCommGroup G] [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) (e : Q →+* ℂ) {f : ∀ j, (Fin g → ℂ) → ι j → ℂ} (d : ∀ j, Differentiable ℂ (f j)) (ne : ∀ z j, f j z ≠ 0)
    (combinatorics_graph_eq_lem_5482 : ∀ l ∈ Λ, ∀ z j, ∃ c : ℂ, f j (z + l) = c • f j z) (al : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∀ j, ∃ (c : ℂ) (w : ι j → Q), f j z = c • (e ∘ w))
    (σ : ℂ →+* ℂ) (s : σ.comp e = e) (z : Fin g → ℂ) : ∃ w, ∀ j, ∃ c : ℂ, (fun i => σ (f j z i)) = c • f j w := by
  obtain ⟨S, hS⟩ := WittSubspaceNs1056.matrix_linear_prop_lem_2 B e d ne combinatorics_graph_eq_lem_5482 al
  have k := (PolynomialRingsNs1530.map σ).2 ((hS (fun j => f j z) (ne z)).2 ⟨z, trivial, fun j => ⟨1, (one_smul _ _).symm⟩⟩)
  rw [← RingHom.comp_assoc, s] at k
  exact ((hS _ fun j o => ne z j (funext fun i => (map_eq_zero σ).1 (congrFun o i))).1 k).imp fun _ h => h.2

theorem mvpoly_poly_exists_of_ideal_prime_lem : CanonicalHeights.ArtinGaloisStruct436 := by
  intro g G _ e Λ u B I I' h_eq_hyp_2504 h_step_hyp_37150 H H' ϑ h_step_hyp_49074 y t t' ne hy inj al z a m
  have combinatorics_graph_eq_lem_5482 : ∀ l ∈ Λ, ∀ z, (∃ c : ℂ, ϑ (z + l) = c • ϑ z) ∧ ∃ c : ℂ, h_step_hyp_49074 (z + l) = c • h_step_hyp_49074 z := fun l q z =>
    ⟨(t.convex_measure_exists_lem_240 l q).elim fun _ h => ⟨_, h.2 z⟩, (t'.convex_measure_exists_lem_240 l q).elim fun _ h => ⟨_, h.2 z⟩⟩
  have artin_galois_eq_lem_1714 : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → (∃ (c : ℂ) (w : I → Q), ϑ z = c • (e ∘ w)) ∧ ∃ (c : ℂ) (w : I' → Q), h_step_hyp_49074 z = c • (e ∘ w) := fun z n p q =>
    ⟨(B.tor z n p q).elim fun a h => (hy z a h).imp fun _ r => ⟨y a, r⟩, al z n p q⟩
  obtain ⟨c₀, h₀⟩ := hy z a m
  refine WittSubspaceNs1056.linear_recurrence_le_lem (fun x h => CoreArithmeticNs1168.K.artin_galois_mem_lem_1382 1 e.fieldRange h) (ne z).2 fun σ s => ?_
  obtain ⟨w, h⟩ := @WittSubspaceNs1056.conj g G Bool _ _ (@Bool.rec (fun _ => Type) I I') (@Bool.rec (fun b => Fintype (@Bool.rec (fun _ => Type) I I' b)) h_eq_hyp_2504 h_step_hyp_37150) Λ u B e
    (@Bool.rec (fun b => (Fin g → ℂ) → @Bool.rec (fun _ => Type) I I' b → ℂ) ϑ h_step_hyp_49074) (Bool.forall_bool.2 ⟨t.diff, t'.diff⟩) (fun z => Bool.forall_bool.2 (ne z))
    (fun l q z => Bool.forall_bool.2 (combinatorics_graph_eq_lem_5482 l q z)) (fun z n p q => Bool.forall_bool.2 (artin_galois_eq_lem_1714 z n p q)) σ s z
  obtain ⟨c, p⟩ : ∃ c : ℂ, (fun i => σ (ϑ z i)) = c • ϑ w := h false
  obtain ⟨c', p'⟩ : ∃ c : ℂ, (fun i => σ (h_step_hyp_49074 z i)) = c • h_step_hyp_49074 w := h true
  obtain ⟨c'', q⟩ := (combinatorics_graph_eq_lem_5482 _ (neg_mem (inj z w _ (WittSubspaceNs1056.abs_le_of_sum_lem s (ne z).1 h₀ p))) z).2
  rw [neg_sub, add_sub_cancel] at q
  exact ⟨c' * c'', p'.trans (by rw [q, smul_smul])⟩
end CanonicalHeights.P
