import Proofs.MvPolynomial.MvpolyFinsetCoeffMem2
import Foundations.WittVector.WittMvpolyPoly4
import Proofs.WittVector.WittMvpolyFinrankDefs2

noncomputable section

namespace aux_sym_4781.AuxNs3761

open MvPolynomial aux_sym_6310

theorem witt_eq_of_ring_hom_lem_8 (p : ℕ) [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    {m : ℕ} (x₀ : A) (y : Fin m → A) :
    WittVector.map g (aux_sym_8528.wittDef p x₀ y) = aux_sym_8528.wittDef p (g x₀)
        (fun j => g (y j)) := by
  ext (_ | j)
  · simp [aux_sym_8528.wittDef]
  · simp only [WittVector.map_coeff, aux_sym_8528.wittDef, WittVector.coeff_mk]
    split_ifs <;> simp

variable (p : ℕ) [Fact p.Prime]

private def wittDef_8 {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ)
    (i₀ i : Fin s) : WittVector p A :=
  aux_sym_8528.wittDef p 1 (fun j => y (i₀, j)) ^ n *
    (if i = i₀ then 1 else aux_sym_8528.wittDef p 1 fun j => y (i, j))

private theorem witt_eq_of_ring_hom_lem_2 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (wittDef_8 p y n i₀ i) = wittDef_8 p (fun v => g (y v)) n i₀ i := by
  unfold wittDef_8
  split_ifs <;> simp [witt_eq_of_ring_hom_lem_8]

private def coeffDef_32 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s)
    (v : Fin s × Fin m) : aux_sym_8528.mvpolyDef_24 R s m :=
  (wittDef_8 p (X : Fin s × Fin m → aux_sym_8528.mvpolyDef_24 R s m) (e v.1 % (p : ℤ) ^ m).toNat
      i₀ v.1).coeff (v.2 + 1)

private theorem aeval_eq_lem_12 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ)
    (i₀ : Fin s) :
    aux_sym_8528.aux_decl_568 p R m e i₀ = aeval (coeffDef_32 p R m e i₀) :=
  rfl

omit [Fact p.Prime] in
private theorem aux_lem_26990 {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    AuxNs5581 (mvpolyFinsetDef (R := R) (aux_sym_8528.auxDef_1566 p (s := s) (m := m))) 0 m
      (aux_sym_8528.wittDef p (A := aux_sym_8528.mvpolyDef_24 R s m) 1
        fun j => X (i, j)) := by
  rintro (_ | j) _
  · simpa [aux_sym_8528.wittDef] using
      (mvpolyFinsetDef (R := R) (aux_sym_8528.auxDef_1566 p (s := s) (m := m))).one
  · simp only [aux_sym_8528.wittDef, WittVector.coeff_mk]
    split_ifs with h
    · refine aux_mono_lem_91 _ (le_of_eq ?_)
        (mvpoly_mem_lem_4 (R := R) (aux_sym_8528.auxDef_1566 p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [aux_sym_8528.auxDef_1566]
      push_cast
      ring
    · exact zero_mem _

private theorem coeff_mem_lem_65 {R : Type} [CommRing R] {s m : ℕ}
    [CharP (aux_sym_8528.mvpolyDef_24 R s m) p] (n : ℕ) (i₀ : Fin s) (v : Fin s × Fin m) :
    (wittDef_8 p (X : Fin s × Fin m → aux_sym_8528.mvpolyDef_24 R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      auxDef_8765 (aux_sym_8528.auxDef_1566 p) (aux_sym_8528.auxDef_1566 p v : ℤ) := by
  have hm := aux_mono_lem_91 (R := R) (aux_sym_8528.auxDef_1566 p (s := s) (m := m))
  have h1 : AuxNs5581 (mvpolyFinsetDef (R := R) (aux_sym_8528.auxDef_1566 p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else aux_sym_8528.wittDef p (A := aux_sym_8528.mvpolyDef_24 R s m) 1
          fun j => X (v.1, j)) := by
    split_ifs
    · exact aux_sym_3264.toR hm aux_sym_3264.aux_sym_62
    · exact aux_lem_26990 p v.1
  have h : AuxNs5581 (mvpolyFinsetDef (R := R) (aux_sym_8528.auxDef_1566 p (s := s) (m := m))) 0 m
      (wittDef_8 p (X : Fin s × Fin m → aux_sym_8528.mvpolyDef_24 R s m) n i₀ v.1) := by
    rw [wittDef_8]
    simpa only [add_zero] using AuxNs5581.mul hm (AuxNs5581.pow hm (aux_lem_26990 p i₀) n) h1
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [aux_sym_8528.auxDef_1566]
  push_cast
  ring

theorem witt_submodule_eq_of_prime_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : aux_sym_8528.mvpolyDef_24 R s m) :
    (∀ N, AuxNs5760 (aux_sym_8528.auxDef_1566 p) N Q →
        AuxNs5760 (aux_sym_8528.auxDef_1566 p) N (aux_sym_8528.aux_decl_568 p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (aux_sym_8528.aux_decl_568 p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (aux_sym_8528.aux_decl_568 p R m e i₀ Q) =
          eval₂ f (fun v => ((aux_sym_8528.wittDef p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else aux_sym_8528.wittDef p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q := by
  classical
  refine ⟨fun N hQ => ?_, fun V hQ b => ?_, fun A _ f v' => ?_⟩
  · rcases subsingleton_or_nontrivial R with hR | hR
    · intro b hb
      exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
    have : CharP (aux_sym_8528.mvpolyDef_24 R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (aux_sym_8528.mvpolyDef_24 R s m)).injective p
    rw [← iff_of_mvpoly_lem_7] at hQ ⊢
    rw [aeval_eq_lem_12]
    exact aeval_mem_of_mvpoly_lem_23 _ _ _ (fun v => coeff_mem_lem_65 p _ i₀ v) hQ
  · have hφ (v : Fin s × Fin m) :
        coeffDef_32 p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
      ⟨coeffDef_32 p K m e i₀ v, by
        rw [coeffDef_32, coeffDef_32, ← WittVector.map_coeff, witt_eq_of_ring_hom_lem_2]
        simp [map_X]⟩
    rw [aeval_eq_lem_12, Q.as_sum, map_sum, coeff_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
    obtain ⟨P, hP⟩ := prod_mem (fun v _ => pow_mem (hφ v) _ :
      ∀ v ∈ c.support, coeffDef_32 p R m e i₀ v ^ c v ∈ _)
    rw [Finsupp.prod, ← hP, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (hQ c)
  · have hk : (eval₂Hom f v').comp (algebraMap R (aux_sym_8528.mvpolyDef_24 R s m)) = f :=
      RingHom.ext fun r => by simp
    change eval₂Hom f v' (aux_sym_8528.aux_decl_568 p R m e i₀ Q) = _
    rw [aeval_eq_lem_12, aeval_def, eval₂_comp_left, hk]
    congr 1
    funext v
    rw [Function.comp_apply, coeffDef_32, ← WittVector.map_coeff, witt_eq_of_ring_hom_lem_2]
    simp [wittDef_8]

end aux_sym_4781.AuxNs3761
