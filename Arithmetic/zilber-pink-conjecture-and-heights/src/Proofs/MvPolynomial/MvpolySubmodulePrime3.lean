import Proofs.MvPolynomial.MvpolyAlgHomPrime3
import Proofs.WittVector.WittMvpolyAlgHom12
import Proofs.WittVector.WittMvpolyRingHom49
import Proofs.WittVector.WittMvpolySubmodule125

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section h_step_9205
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem aux_lem_14762 :
    aux_sym_240 (κ := κ) (φ := φ) (s := s) p n =
      rename (AuxNs2270.aux_decl_674 (h_step_5712 := fun _ : ι => n) (dep := aux_sym_2524 ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl

theorem aux_mem_lem_1190 {γ : ℝ} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)} (hQ : Q ∈ submoduleDef_45 p _ _ 1 γ) :
    aux_sym_240 (κ := κ) (φ := φ) (s := s) p n Q ∈ submoduleDef_45 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) 1 γ := by
  rw [aux_lem_14762]
  exact AuxNs2270.aux_mem_lem_1915 _ hQ

theorem mem_of_mvpoly_lem_29 (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (aux_sym_1256.aux_sym_7932 p)) (hP : P.totalDegree ≤ k) :
    aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) P ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := mem_of_mvpoly_lem_114 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine aux_sym_6919.2 fun a ha => ?_
  rw [aux_iff_lem_956.1 h a ha]
  have h_step_23905 : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast h_step_23905

theorem aeval_mem_of_mvpoly_lem_50 (ρ : κ → MvPolynomial ι ℤ) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n)
    (B : aux_sym_87 (fun _ : κ => n)) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (fun c => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ c))
      (monomial B 1) ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 (k * aux_sym_377 p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) (m + 1) Finset.univ) 1 m
      (aux_sym_3790 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) l) := fun l => by
    have h := mem_of_finset_lem_39 (p := p) (dep := fun _ : ι => m + 1) (K := aux_sym_1256.aux_sym_7932 p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (aeval (aux_sym_3790 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p)) (ρ c)) := fun c => by
    have h := AuxNs4345.aeval_of_witt_mvpoly_lem_2 (AuxNs2270.aux_mono_lem_158 (p := p)) zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : aux_sym_1256.aux_sym_7932 p)) ∈ submoduleDef_45 p (fun _ : κ => m + 1) (aux_sym_1256.aux_sym_7932 p) 1 (aux_sym_377 p 1 B) := by
    refine aux_sym_6919.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact AuxNs2270.aux_mem_lem_1242 (fun _ => le_rfl) hz hA

end h_step_9205

theorem aux_lem_1880 : mvpolyPrimeAevalDef_6 := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  constructor
  · intro j hj f
    have h0 : (MvPolynomial.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) (u j f)).support ⊆ (u j f).support :=
      support_map_subset _ _
    have h1 : (MvPolynomial.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) (u j f)).totalDegree ≤ k := by
      refine le_trans ?_ (hu j hj f)
      unfold totalDegree
      exact Finset.sup_mono h0
    exact aux_mem_lem_1190 (mem_of_mvpoly_lem_29 hn _ h1)
  · intro B
    exact aux_mem_lem_1190 (aeval_mem_of_mvpoly_lem_50 ρ hρ hn B)

end aux_sym_5167.aux_sym_10514
