import Proofs.MvPolynomial.MvpolySubmoduleAlgHom14
import Proofs.WittVector.WittMvpolyAlgHom5
import Proofs.WittVector.WittMvpolyRingHom3
import Proofs.WittVector.WittMvpolySubmodule34

section

noncomputable section
namespace aux_sym_4781.aux_sym_319
open scoped NNReal BigOperators
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {ι κ φ : Type} {n s : ℕ} {p : ℕ} [Fact p.Prime]

private theorem aux_mem_lem_2749 {γ : ℝ} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n}
    (hQ : Q ∈ submoduleDef_45 p _ _ 1 γ) :
    algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n Q ∈ submoduleDef_45 p (aux_sym_7386 ι κ φ n s) _ 1 γ :=
  AuxNs2270.aux_mem_lem_1915 (dep := aux_sym_7386 ι κ φ n s) (φ := Sum.inl) (fun _ => rfl) hQ

private theorem aux_mem_lem_212 [Finite ι] (hn : 0 < n) {k : ℕ} {P : MvPolynomial ι (aux_sym_1256.aux_sym_7932 p)}
    (hP : P.totalDegree ≤ k) :
    aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) P ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 k := by
  classical
  cases nonempty_fintype ι
  rw [← sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => aux_sym_6919.2 fun a ha => ?_
  rw [aux_iff_lem_956.1 (mem_of_mvpoly_lem_114 (fun _ => hn) (homogeneousComponent_isHomogeneous δ P)) a ha]
  exact_mod_cast (Finset.mem_range_succ_iff.1 hδ).trans hP

private theorem aux_mem_lem_1381 [Finite ι] [Finite κ] (ρ : κ → MvPolynomial ι ℤ) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n) (B : aux_sym_87 fun _ : κ => n) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n)
        (fun c => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ c)) (monomial B 1) ∈
      submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 (k * aux_sym_377 p 1 B) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu (l : ι) : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) (m + 1) Finset.univ)
      1 m (aux_sym_3790 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) l) := by
    simpa using mem_of_finset_lem_39 (p := p) (dep := fun _ : ι => m + 1) (K := aux_sym_1256.aux_sym_7932 p)
      (n := m + 1) Finset.univ l m
  have hz (c : κ) : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) (m + 1) Finset.univ)
      (k : ℤ) m (aeval (aux_sym_3790 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p)) (ρ c)) := by
    simpa using AuxNs4345.aeval_of_witt_mvpoly_lem_2 (AuxNs2270.aux_mono_lem_158 (p := p)) zero_le_one hu (hρ c)
  refine AuxNs2270.aux_mem_lem_1242 (fun _ => le_rfl) hz (aux_sym_6919.2 fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

theorem aux_lem_12918 : mvpolyPrimeAevalDef := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  refine ⟨fun j hj f => aux_mem_lem_2749 (aux_mem_lem_212 hn ?_),
    fun B => aux_mem_lem_2749 (aux_mem_lem_1381 ρ hρ hn B)⟩
  exact (Finset.sup_mono (support_map_subset _ _)).trans (hu j hj f)

end aux_sym_4781.aux_sym_319
