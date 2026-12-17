import Proofs.Padic.PadicMatrixTrace
import Proofs.Padic.PadicPolyMatrixEq5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958.AuxStruct292
open Matrix aux_sym_3199
open aux_sym_9078 (AuxNs196 aux_sym_6975 aux_sym_2941)
variable {g l : ℕ} [Fact l.Prime]

theorem aux_mem_lem_1636 {G : Set (AuxNs196 g ℚ_[l])} (h : ∀ x ∈ G, aux_sym_92 x = -x) {x : AuxNs196 g ℚ_[l]} (m : x ∈ aux_sym_7932 G) : aux_sym_92 x ∈ aux_sym_7932 G := by
  obtain ⟨⟨x', n⟩, s, p⟩ := m
  have a : ∀ x ∈ Algebra.adjoin ℚ_[l] G, aux_sym_92 x ∈ Algebra.adjoin ℚ_[l] G := fun x m => by
    obtain ⟨y, a, b⟩ := aux_eq_lem_11378 (Q := J (Fin g) ℚ_[l])
      (fun x m => ⟨-x, neg_mem (Algebra.subset_adjoin m), by rw [aux_lem_23440, h x m]⟩) m
    rwa [aux_sym_7060 b]
  have k : ∀ {a b : AuxNs196 g ℚ_[l]}, (∀ z ∈ G, a * z * b ∈ G) → ∀ z ∈ G, aux_sym_92 b * z * aux_sym_92 a ∈ G := fun e z m => by
    have := h _ (e z m)
    rw [aux_lem_10103, aux_lem_10103, h z m, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    rw [this]; exact e z m
  refine ⟨⟨aux_sym_92 x', a _ n.m, a _ n.m', by rw [← aux_lem_10103, n.symm.i, aux_lem_22058],
    fun z m => ⟨k (fun z m => (n.g z m).2) z m, k (fun z m => (n.g z m).1) z m⟩⟩, s, fun j => ?_⟩
  have e : ∀ j : ℕ, aux_sym_92 x ^ j = aux_sym_92 (x ^ j) := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, aux_lem_22058]
    | succ j ih => rw [pow_succ, ih, pow_succ', aux_lem_10103]
  rw [aux_sym_9445, e, aux_sym_92, ← smul_mul_assoc, ← mul_smul_comm]
  exact of_subring_lem_23 (p j)
theorem eq_of_matrix_alg_hom_lem_4 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Matrix ι ι ℚ_[l] →ₐ[ℚ_[l]] Matrix κ κ ℚ_[l]) (i : Function.Injective Ψ) {G : Set (Matrix ι ι ℚ_[l])}
    {x : Matrix κ κ ℚ_[l]} (m : x ∈ aux_sym_7932 (Ψ '' G)) : ∃ a ∈ aux_sym_7932 G, Ψ a = x := by
  obtain ⟨⟨x', m, m', e, n⟩, p⟩ := m
  rw [← AlgHom.map_adjoin, Subalgebra.mem_map] at m m'
  obtain ⟨a, m, rfl⟩ := m
  obtain ⟨a', m', rfl⟩ := m'
  refine ⟨a, ⟨⟨a', m, m', i (by rw [map_mul, map_one, e]), fun z c => ?_⟩, of_matrix_alg_hom_lem_2 Ψ i p⟩, rfl⟩
  simpa only [← map_mul, i.mem_set_image] using n _ ⟨z, c, rfl⟩

theorem aux_lem_14092 (l1 : aux_sym_9078.AuxNs382) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6612 : auxDef_6514) (r1 : auxDef_8587) : cardDef_149 := fun D g =>
  ⟨(Fintype.card (aux_sym_6975 g)).factorial, fun y U ρ τ i u M M0 => by
  obtain ⟨_, z⟩ := r1 D g
  replace z := z y U ρ τ i u
  have b := u.re.2.2.2.1
  obtain ⟨N, aux_sym_3759, o⟩ := aux_sym_4440 u.re.1.1.2.1 ((aux_sym_5655 D U y).2 u.re.1).2.1 (fun x h => (b x h).2) u.im.1 u.im.2.2
  have m0 := (Fintype.card (aux_sym_6975 g)).factorial_pos
  generalize (Fintype.card (aux_sym_6975 g)).factorial = m at m0 o
  replace o : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ Submonoid.closure (aux_sym_4881 U ρ i m l), (N : ℚ_[l]) • x ∈ padicMatrixSubringDef l :=
    fun l _ => o _ (PadicInt.subring l)
  have L : ∀ l : ℕ, ∃ s : ℕ, ∀ [Fact l.Prime], ∀ x ∈ Submonoid.closure (aux_sym_4881 U ρ i m l ∪ aux_sym_7932 (aux_sym_4881 U ρ i m l)), aux_sym_9445 s x := fun l => by
    by_cases p : l.Prime
    swap
    · exact ⟨0, @fun h => (p h.1).elim⟩
    haveI := Fact.mk p
    obtain ⟨Λ, _, ε, e⟩ := matrix_exists_of_subalgebra_lem (Algebra.adjoin ℚ_[l] (aux_sym_4881 U ρ i m l))
    obtain ⟨_, _, d⟩ := z.dA
    obtain ⟨s, c, c1, c2⟩ := Nat.exists_eq_pow_mul_and_not_dvd aux_sym_3759.ne' l p.ne_one
    have c0 : c ≠ 0 := fun e => c1 (e ▸ dvd_zero l)
    obtain ⟨s, h⟩ := aux_sym_5268.aux_sym_176 ⟨e, by rw [z.aux_sym_7356 m l m0]; exact ⟨_, _, d.aux_sym_10091⟩, s, fun x h => by
      have := aux_lem_15538 (padic_mem_lem c1) (o l x h)
      rwa [c2, mul_comm, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 c0), Nat.cast_pow,
        ← _root_.zpow_natCast] at this⟩
    exact ⟨s, @fun _ => h⟩
  choose s hs using L
  obtain ⟨B, B', aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_640 (fun l _ => Submonoid.closure (aux_sym_4881 U ρ i m l ∪ {x ∈ aux_sym_7932 (aux_sym_4881 U ρ i m l) | l ∣ M}))
    (N := (∏ l ∈ M.divisors, l ^ s l) * N)
    (Nat.mul_pos (Finset.prod_pos fun l h => pow_pos (Nat.pos_of_mem_divisors h) _) aux_sym_3759) fun l _ x h => by
      by_cases d : l ∣ M
      · obtain ⟨c, e⟩ := (Finset.dvd_prod_of_mem (fun l => l ^ s l) (Nat.mem_divisors.2 ⟨d, M0.ne'⟩)).mul_right N
        rw [e, mul_comm, Nat.cast_mul, mul_smul, Nat.cast_pow, ← _root_.zpow_natCast]
        exact aux_lem_15538 (natCast_mem _ c) (hs l x (Submonoid.closure_mono (Set.union_subset_union_right _ fun _ => And.left) h))
      rw [Nat.cast_mul, mul_smul]
      exact aux_lem_15538 (natCast_mem _ _) (o l x (Submonoid.closure_mono (Set.union_subset subset_rfl fun _ a => (d a.2).elim) h))
  obtain ⟨E, e⟩ := aux_sym_6622 aux_sym_7014 aux_sym_619
  have c := (l1 g).1 τ u.re.2.1
  have p : aux_sym_7730 y U ρ i (J (Fin g) ℚ) (aux_sym_9078.aux_sym_822 τ) := ⟨u.re.1, u.re.2.2.1, fun x h => ⟨(b x h).1, u.im.2.2 x h, (b x h).2⟩,
    ⟨u.im.1, u.im.2.1⟩, ⟨c.1, by rw [aux_sym_7157]; exact c.2.2.1, fun x h => (aux_sym_6612 D g U ρ y τ u.re x h).2⟩, u.un, u.aux_sym_822⟩
  obtain ⟨τ', -, u'⟩ := p.aux_sym_3782 E
  have q : ∀ (l : ℕ) [Fact l.Prime], aux_sym_4881 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) (E.Ψ ℚ i) m l = E.Ψ ℚ_[l] '' aux_sym_4881 U ρ i m l :=
    fun l _ => eq_of_matrix_alg_hom_lem_2 (E.Ψ ℚ) (E.Ψ ℚ_[l]) (E.map _) m (PadicInt.subring l)
  have sp : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ aux_sym_4881 U ρ i m l, aux_sym_92 x = -x := fun l _ x h =>
    aux_iff_lem_278.1 (mem_of_linear_map_subring_lem_2 u.im.2.1 (fun x h => (b x h).1) m (PadicInt.subring l) x h)
  refine ⟨_, τ', _, ⟨u', m0, fun l _ x h => ?_, fun l _ d x h => ?_⟩, fun r c => ⟨c.1, fun A h k t n => ?_⟩⟩
  · rw [q] at h
    obtain ⟨x, h, rfl⟩ := h
    have := aux_sym_2634 l x (Submonoid.subset_closure (.inl h))
    exact e _ _ x this (by rw [← aux_sym_92, sp l x h, mul_neg, neg_mul]; exact neg_mem this)
  · rw [q] at h
    obtain ⟨x, a, rfl⟩ := eq_of_matrix_alg_hom_lem_4 _ (E.inj _) h
    exact e _ _ x (aux_sym_2634 l x (Submonoid.subset_closure (.inr ⟨a, d⟩)))
      (aux_sym_2634 l _ (Submonoid.subset_closure (.inr ⟨aux_mem_lem_1636 (sp l) a, d⟩)))
  obtain ⟨A, a, rfl⟩ : ∃ a ∈ Algebra.adjoin ℚ (ρ '' U), E.Ψ ℚ a = A := by
    rw [← Subalgebra.mem_map, AlgHom.map_adjoin, Set.image_image]; exact h
  exact c.2 A a (fun x a => E.inj ℚ (by rw [map_mul, map_mul]; exact k x a)) t
    (AlgHom.spectrum_apply_subset (E.Ψ ℂ) (aux_sym_7848 ℂ A) (by rw [← E.map]; exact n))⟩

end aux_sym_6671.aux_sym_4958.AuxStruct292
