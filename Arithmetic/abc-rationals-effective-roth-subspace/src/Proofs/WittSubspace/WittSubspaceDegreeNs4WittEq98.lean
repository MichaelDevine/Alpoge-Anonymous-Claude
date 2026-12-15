import Proofs.PolynomialRings.ExplicitBoundsWittSubspaceMem
import Foundations.WittJets.WittJetPolynomialsWittSubspace328
import Proofs.WittSubspace.WittSubspaceNs940FinrankSubmoduleMono

noncomputable section

namespace ExplicitBounds.WittSubspaceDegreeNs4

open MvPolynomial WittJetPolynomials

theorem witt_eq_lem_98 (p : ℕ) [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    {m : ℕ} (x₀ : A) (y : Fin m → A) :
    WittVector.map g (WittSubspaceNs940.IsWittAbsLtPred p x₀ y) = WittSubspaceNs940.IsWittAbsLtPred p (g x₀)
        (fun j => g (y j)) := by
  ext (_ | j)
  · simp [WittSubspaceNs940.IsWittAbsLtPred]
  · simp only [WittVector.map_coeff, WittSubspaceNs940.IsWittAbsLtPred, WittVector.coeff_mk]
    split_ifs <;> simp

variable (p : ℕ) [Fact p.Prime]

private def wittDef_44 {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ)
    (i₀ i : Fin s) : WittVector p A :=
  WittSubspaceNs940.IsWittAbsLtPred p 1 (fun j => y (i₀, j)) ^ n *
    (if i = i₀ then 1 else WittSubspaceNs940.IsWittAbsLtPred p 1 fun j => y (i, j))

private theorem witt_eq_lem_26 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (wittDef_44 p y n i₀ i) = wittDef_44 p (fun v => g (y v)) n i₀ i := by
  unfold wittDef_44
  split_ifs <;> simp [witt_eq_lem_98]

private def wittSubspaceDef_698 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s)
    (v : Fin s × Fin m) : WittSubspaceNs940.mvpolyPolyDef_128 R s m :=
  (wittDef_44 p (X : Fin s × Fin m → WittSubspaceNs940.mvpolyPolyDef_128 R s m) (e v.1 % (p : ℤ) ^ m).toNat
      i₀ v.1).coeff (v.2 + 1)

private theorem witt_subspace_eq_lem_244 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ)
    (i₀ : Fin s) :
    WittSubspaceNs940.prime_prop_lem_6 p R m e i₀ = aeval (wittSubspaceDef_698 p R m e i₀) :=
  rfl

omit [Fact p.Prime] in
private theorem witt_subspace_prop_lem_810 {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    WittSubspaceNs982 (mvpolyPolyDef_166 (R := R) (WittSubspaceNs940.wittSubspaceDef_150 p (s := s) (m := m))) 0 m
      (WittSubspaceNs940.IsWittAbsLtPred p (A := WittSubspaceNs940.mvpolyPolyDef_128 R s m) 1
        fun j => X (i, j)) := by
  rintro (_ | j) _
  · simpa [WittSubspaceNs940.IsWittAbsLtPred] using
      (mvpolyPolyDef_166 (R := R) (WittSubspaceNs940.wittSubspaceDef_150 p (s := s) (m := m))).one
  · simp only [WittSubspaceNs940.IsWittAbsLtPred, WittVector.coeff_mk]
    split_ifs with h
    · refine mvpoly_poly_mono_iff_lem _ (le_of_eq ?_)
        (mvpoly_poly_supp_mem_lem_4 (R := R) (WittSubspaceNs940.wittSubspaceDef_150 p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [WittSubspaceNs940.wittSubspaceDef_150]
      push_cast
      ring
    · exact zero_mem _

private theorem coeff_mem_lem_228 {R : Type} [CommRing R] {s m : ℕ}
    [CharP (WittSubspaceNs940.mvpolyPolyDef_128 R s m) p] (n : ℕ) (i₀ : Fin s) (v : Fin s × Fin m) :
    (wittDef_44 p (X : Fin s × Fin m → WittSubspaceNs940.mvpolyPolyDef_128 R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      mvpolyPolyDef_922 (WittSubspaceNs940.wittSubspaceDef_150 p) (WittSubspaceNs940.wittSubspaceDef_150 p v : ℤ) := by
  have hm := mvpoly_poly_mono_iff_lem (R := R) (WittSubspaceNs940.wittSubspaceDef_150 p (s := s) (m := m))
  have h1 : WittSubspaceNs982 (mvpolyPolyDef_166 (R := R) (WittSubspaceNs940.wittSubspaceDef_150 p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else WittSubspaceNs940.IsWittAbsLtPred p (A := WittSubspaceNs940.mvpolyPolyDef_128 R s m) 1
          fun j => X (v.1, j)) := by
    split_ifs
    · exact LinearRecurrenceNs54.toR hm LinearRecurrenceNs54.mvpoly_poly_eq_lem
    · exact witt_subspace_prop_lem_810 p v.1
  have h : WittSubspaceNs982 (mvpolyPolyDef_166 (R := R) (WittSubspaceNs940.wittSubspaceDef_150 p (s := s) (m := m))) 0 m
      (wittDef_44 p (X : Fin s × Fin m → WittSubspaceNs940.mvpolyPolyDef_128 R s m) n i₀ v.1) := by
    rw [wittDef_44]
    simpa only [add_zero] using WittSubspaceNs982.mul hm (WittSubspaceNs982.pow hm (witt_subspace_prop_lem_810 p i₀) n) h1
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [WittSubspaceNs940.wittSubspaceDef_150]
  push_cast
  ring

theorem submodule_coeff_mem_of_prime_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : WittSubspaceNs940.mvpolyPolyDef_128 R s m) :
    (∀ N, PolynomialRingsNs1934 (WittSubspaceNs940.wittSubspaceDef_150 p) N Q →
        PolynomialRingsNs1934 (WittSubspaceNs940.wittSubspaceDef_150 p) N (WittSubspaceNs940.prime_prop_lem_6 p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (WittSubspaceNs940.prime_prop_lem_6 p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (WittSubspaceNs940.prime_prop_lem_6 p R m e i₀ Q) =
          eval₂ f (fun v => ((WittSubspaceNs940.IsWittAbsLtPred p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else WittSubspaceNs940.IsWittAbsLtPred p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q := by
  classical
  refine ⟨fun N hQ => ?_, fun V hQ b => ?_, fun A _ f v' => ?_⟩
  · rcases subsingleton_or_nontrivial R with hR | hR
    · intro b hb
      exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
    have : CharP (WittSubspaceNs940.mvpolyPolyDef_128 R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (WittSubspaceNs940.mvpolyPolyDef_128 R s m)).injective p
    rw [← polynomial_rings_iff_of_mvpoly_poly_lem_32] at hQ ⊢
    rw [witt_subspace_eq_lem_244]
    exact polynomial_rings_mem_of_mvpoly_poly_lem_82 _ _ _ (fun v => coeff_mem_lem_228 p _ i₀ v) hQ
  · have hφ (v : Fin s × Fin m) :
        wittSubspaceDef_698 p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
      ⟨wittSubspaceDef_698 p K m e i₀ v, by
        rw [wittSubspaceDef_698, wittSubspaceDef_698, ← WittVector.map_coeff, witt_eq_lem_26]
        simp [map_X]⟩
    rw [witt_subspace_eq_lem_244, Q.as_sum, map_sum, coeff_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
    obtain ⟨P, hP⟩ := prod_mem (fun v _ => pow_mem (hφ v) _ :
      ∀ v ∈ c.support, wittSubspaceDef_698 p R m e i₀ v ^ c v ∈ _)
    rw [Finsupp.prod, ← hP, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (hQ c)
  · have hk : (eval₂Hom f v').comp (algebraMap R (WittSubspaceNs940.mvpolyPolyDef_128 R s m)) = f :=
      RingHom.ext fun r => by simp
    change eval₂Hom f v' (WittSubspaceNs940.prime_prop_lem_6 p R m e i₀ Q) = _
    rw [witt_subspace_eq_lem_244, aeval_def, eval₂_comp_left, hk]
    congr 1
    funext v
    rw [Function.comp_apply, wittSubspaceDef_698, ← WittVector.map_coeff, witt_eq_lem_26]
    simp [wittDef_44]

end ExplicitBounds.WittSubspaceDegreeNs4
