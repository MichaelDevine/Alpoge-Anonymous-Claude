import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.MvPolynomial.MvpolySubmoduleIdeal3
import Proofs.MvPolynomial.MvpolyRingHomSubfieldEq
import Proofs.Submodule.SubmoduleRingHomComplexNeZero
set_option autoImplicit false

namespace aux_sym_3085.P
open AuxNs1944 aux_sym_2950.T AuxNs2092.K
theorem aux_sym_9507.aux_sym_38 {g : ℕ} {G J : Type} [AddCommGroup G] [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) (e : Q →+* ℂ) {f : ∀ j, (Fin g → ℂ) → ι j → ℂ} (d : ∀ j, Differentiable ℂ (f j)) (ne : ∀ z j, f j z ≠ 0)
    (aux_sym_9551 : ∀ l ∈ Λ, ∀ z j, ∃ c : ℂ, f j (z + l) = c • f j z) (al : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∀ j, ∃ (c : ℂ) (w : ι j → Q), f j z = c • (e ∘ w)) :
    ∃ S : Finset (MvPolynomial (Σ j, ι j) aux_sym_924), ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (aux_sym_7044 (e.comp (algebraMap aux_sym_924 aux_sym_4014)) S P ↔ ∃ z ∈ (Set.univ : Set (Fin g → ℂ)), ∀ j, ∃ c : ℂ, P j = c • f j z) := by
  obtain ⟨n, Λ', F, le, T⟩ := B.aux_sym_3763
  obtain ⟨⟨C, cp, hC⟩, de⟩ := aux_sym_9507.aux_sym_5846 B.aux_sym_5846.2
  have aux_sym_5420 : ∀ j, AnalyticOnNhd ℂ (f j) Set.univ := fun j => complex_of_deriv_lem_4 isOpen_univ (d j).differentiableOn
  have pr : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, F z = c • F w := fun z w m => (T.inj z w).2 (le m)
  have co : AuxStruct5 (J := Unit) (ι := fun _ => Fin n) Set.univ fun _ => F := ⟨isOpen_univ, isPreconnected_univ, fun _ => complex_of_deriv_lem_4 isOpen_univ T.diff.differentiableOn, fun z _ _ => T.ne z,
    ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, fun _ => pr z w h.2⟩⟩, fun z _ t h => (h ()).elim fun c q => T.aux_sym_8220 z t c q⟩
  obtain ⟨S, hS⟩ := co.mvpoly_ring_hom_iff_of_compact_lem_2 aux_sym_5420 (fun z _ => ne z) ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, fun j => by
    have := aux_sym_9551 _ h.2 w j
    rwa [add_sub_cancel] at this, fun _ => pr z w h.2⟩⟩
  exact aux_sym_7044.aux_sym_299 aux_sym_5420 (fun z _ => ne z) hS e (T := {z | ∃ n : ℕ, n ≠ 0 ∧ n • z ∈ Λ}) (Set.subset_univ _)
    (fun φ a h z _ => congrFun ((continuousOn_univ.1 a.continuousOn).ext_on de continuous_const h) z) fun z ⟨n, a, b⟩ => al z n a b

theorem aux_sym_9507.conj {g : ℕ} {G J : Type} [AddCommGroup G] [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) (e : Q →+* ℂ) {f : ∀ j, (Fin g → ℂ) → ι j → ℂ} (d : ∀ j, Differentiable ℂ (f j)) (ne : ∀ z j, f j z ≠ 0)
    (aux_sym_9551 : ∀ l ∈ Λ, ∀ z j, ∃ c : ℂ, f j (z + l) = c • f j z) (al : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∀ j, ∃ (c : ℂ) (w : ι j → Q), f j z = c • (e ∘ w))
    (σ : ℂ →+* ℂ) (s : σ.comp e = e) (z : Fin g → ℂ) : ∃ w, ∀ j, ∃ c : ℂ, (fun i => σ (f j z i)) = c • f j w := by
  obtain ⟨S, hS⟩ := aux_sym_9507.aux_sym_38 B e d ne aux_sym_9551 al
  have k := (aux_sym_7044.map σ).2 ((hS (fun j => f j z) (ne z)).2 ⟨z, trivial, fun j => ⟨1, (one_smul _ _).symm⟩⟩)
  rw [← RingHom.comp_assoc, s] at k
  exact ((hS _ fun j o => ne z j (funext fun i => (map_eq_zero σ).1 (congrFun o i))).1 k).imp fun _ h => h.2

theorem aux_sym_299 : aux_sym_3085.auxDef_9491 := by
  intro g G _ e Λ u B I I' h_step_14247 h_step_32806 H H' ϑ h_step_43419 y t t' ne hy inj al z a m
  have aux_sym_9551 : ∀ l ∈ Λ, ∀ z, (∃ c : ℂ, ϑ (z + l) = c • ϑ z) ∧ ∃ c : ℂ, h_step_43419 (z + l) = c • h_step_43419 z := fun l q z =>
    ⟨(t.aux_sym_5201 l q).elim fun _ h => ⟨_, h.2 z⟩, (t'.aux_sym_5201 l q).elim fun _ h => ⟨_, h.2 z⟩⟩
  have aux_sym_2003 : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → (∃ (c : ℂ) (w : I → Q), ϑ z = c • (e ∘ w)) ∧ ∃ (c : ℂ) (w : I' → Q), h_step_43419 z = c • (e ∘ w) := fun z n p q =>
    ⟨(B.tor z n p q).elim fun a h => (hy z a h).imp fun _ r => ⟨y a, r⟩, al z n p q⟩
  obtain ⟨c₀, h₀⟩ := hy z a m
  refine aux_sym_9507.aux_sym_138 (fun x h => AuxNs2092.K.aux_mem_lem_2754 1 e.fieldRange h) (ne z).2 fun σ s => ?_
  obtain ⟨w, h⟩ := @aux_sym_9507.conj g G Bool _ _ (@Bool.rec (fun _ => Type) I I') (@Bool.rec (fun b => Fintype (@Bool.rec (fun _ => Type) I I' b)) h_step_14247 h_step_32806) Λ u B e
    (@Bool.rec (fun b => (Fin g → ℂ) → @Bool.rec (fun _ => Type) I I' b → ℂ) ϑ h_step_43419) (Bool.forall_bool.2 ⟨t.diff, t'.diff⟩) (fun z => Bool.forall_bool.2 (ne z))
    (fun l q z => Bool.forall_bool.2 (aux_sym_9551 l q z)) (fun z n p q => Bool.forall_bool.2 (aux_sym_2003 z n p q)) σ s z
  obtain ⟨c, p⟩ : ∃ c : ℂ, (fun i => σ (ϑ z i)) = c • ϑ w := h false
  obtain ⟨c', p'⟩ : ∃ c : ℂ, (fun i => σ (h_step_43419 z i)) = c • h_step_43419 w := h true
  obtain ⟨c'', q⟩ := (aux_sym_9551 _ (neg_mem (inj z w _ (aux_sym_9507.aux_decl_16 s (ne z).1 h₀ p))) z).2
  rw [neg_sub, add_sub_cancel] at q
  exact ⟨c' * c'', p'.trans (by rw [q, smul_smul])⟩
end aux_sym_3085.P
