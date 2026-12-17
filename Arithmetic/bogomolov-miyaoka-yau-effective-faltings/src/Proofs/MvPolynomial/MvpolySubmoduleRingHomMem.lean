import Proofs.NumberField.NumberFieldMvpolyPrime2
import Proofs.WittVector.WittMvpolySubmodule9

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_10514
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

namespace AuxNs4579

theorem mem_of_prime_list_lem {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → AuxNs265 p} {q : aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N} (x₀ : aux_sym_7815 (AuxNs4792 ι V)) (l : List (aux_sym_7815 (AuxNs4792 ι V)))
    (h0 : q ∈ submoduleDef_144 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ submoduleDef_144 p dep N y w) : q ∈ submoduleDef_144 p dep N y (aux_sym_7815.listDef_3 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ submoduleDef_144 p dep N y a ⊓ submoduleDef_144 p dep N y (aux_sym_7815.listDef_3 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem aux_le_lem_5831 : ∀ t : aux_sym_6157 ι κ Unit s, aux_sym_2524 ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold aux_sym_2524
  split <;> omega

theorem aux_lem_9305 [Fintype ι] [Fintype κ] (i : Fin s) (y : aux_sym_3628 p (aux_sym_6157 ι κ Unit s) (aux_sym_1256.aux_sym_7932 p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef (aux_sym_2524 ι κ Unit (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) (aux_sym_6772 κ i) y) (-1) m
      (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := ring_hom_mem_of_finset_lem (dep := aux_sym_2524 ι κ Unit (m + 1) s) (K := aux_sym_1256.aux_sym_7932 p) (n := m + 1) (aux_sym_6772 κ i)
    y (.inl l : aux_sym_6157 ι κ Unit s) (show m < aux_sym_2524 ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := ring_hom_mem_of_finset_lem (dep := aux_sym_2524 ι κ Unit (m + 1) s) (K := aux_sym_1256.aux_sym_7932 p) (n := m + 1) (aux_sym_6772 κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : aux_sym_6157 ι κ Unit s)
    (show m < aux_sym_2524 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [WittMvpolyNs20.aux_mem_lem_891, WittMvpolyNs20.aux_mem_lem_636, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - aux_sym_2524 ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - aux_sym_2524 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (aux_sym_3790 p (aux_sym_2524 ι κ Unit (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (.inl l) -
          aux_sym_3628.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit (m + 1) s)) y (.inl l)) -
        (aux_sym_3790 p (aux_sym_2524 ι κ Unit (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (.inr (.inr (.inr (.inl (i, l))))) -
          aux_sym_3628.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [aux_decl_923, auxDef_9561, aux_sym_3628.map, hy]
    abel
  rw [key]
  exact WittMvpolyNs20.of_witt_lem_46 hm hc

theorem of_mvpoly_lem_281 [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (aux_sym_1120 ι n s k + 1)) (l : ι) :
    mvpolyDef_76 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      mvpolyDef_76 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [mvpolyDef_76, aux_sym_3628.aux_decl_111, aux_sym_7958, aux_sym_2524]

end AuxNs4579

open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845 (aux_mem_lem_966 aux_le_lem_303) in
theorem aux_lem_9002 : AuxNs4579 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N _ _ i C A aux_sym_7604 aux_sym_2868 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have h_step_19844 : aux_sym_240 (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support,
        algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
          ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) := by
    rw [← WittMvpolyNs20.aux_lem_7081 (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← WittMvpolyNs20.aux_lem_14149 (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      aux_decl_174 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [WittMvpolyNs20.aux_lem_4459]
  have aux_sym_8921 : ∀ J : aux_sym_87 (fun _ : ι => m + 1),
      algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        submoduleDef_45 p _ _ 1 aux_sym_7604 := by
    intro J
    have hB := WittMvpolyNs20.mem_of_finset_lem_38 (AuxNs4579.aux_le_lem_5831 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (WittMvpolyNs20.finset_lem_16 (p := p) i) (aux_mem_lem_2196 J hC)
    have hH := WittMvpolyNs20.mem_of_finset_lem_37 (AuxNs4579.aux_le_lem_5831 (ι := ι) (κ := κ) (s := s))
      (WittMvpolyNs20.of_finset_lem_185 (p := p) Finset.univ i) J 1
    rw [WittMvpolyNs20.aux_lem_4459, aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845.finset_eq_lem_42] at hB
    rw [aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845.finset_eq_lem_42] at hH
    exact aux_mem_lem_966 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (aux_sym_3570 hB hH)
  have hoff : ∀ J : aux_sym_87 (fun _ : ι => m + 1), aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N → ∀ i' : Fin s, i' < i →
      algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ i')) (2 * auxDef_12410 k s * N) := by
    intro J aux_sym_5952 i' hi'
    have hB := WittMvpolyNs20.mem_of_finset_lem_38 (AuxNs4579.aux_le_lem_5831 (ι := ι) (κ := κ) (s := s)) le_rfl
      (WittMvpolyNs20.aux_lem_20654 (p := p) hi') (aux_mem_lem_2196 J hC)
    have hH := WittMvpolyNs20.mem_of_finset_lem_37 (AuxNs4579.aux_le_lem_5831 (ι := ι) (κ := κ) (s := s))
      (WittMvpolyNs20.of_finset_lem_185 (p := p) (aux_sym_6772 κ i') i) J 1
    rw [WittMvpolyNs20.aux_lem_4459] at hB
    exact aux_mem_lem_966 (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact aux_sym_5952) (aux_sym_3570 hB hH)
  refine ⟨(aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter (fun J => aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
    fun J aux_sym_5952 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 aux_sym_5952).2
    exact ⟨hJ', aux_sym_8921 J, hoff J hJ'⟩
  ·
    have hsplit : aux_sym_240 (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => ¬ aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A := by
      rw [h_step_19844, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support (fun J => aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have h_step_50906 : ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => ¬ aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        aux_sym_8139 p (aux_sym_2524 ι κ Unit (m + 1) s) (aux_sym_1256.aux_sym_7932 p) N :=
      Submodule.sum_mem _ fun J _ => aux_iff_lem_1151.2 fun a ha => (aux_sym_6919.1 (aux_sym_3570 (aux_sym_8921 J) hA) a ha).trans_lt hN
    have aux_sym_2202 : ∀ g : ι → Fin (aux_sym_1120 ι (m + 1) s k + 1),
        ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => ¬ aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        submoduleComapDef (aux_sym_2524 ι κ Unit (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (mvpolyDef_76 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (aux_sym_5845 (aux_sym_6772 κ i)) (2 * auxDef_12410 k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J aux_sym_5952 => ?_
      have hJ' : 2 * auxDef_12410 k s * N < aux_sym_377 p 1 J := not_le.1 (Finset.mem_filter.1 aux_sym_5952).2
      have hI := WittMvpolyNs20.mem_of_finset_lem_19 (AuxNs4579.aux_le_lem_5831 (ι := ι) (κ := κ) (s := s))
        (AuxNs4579.aux_lem_9305 (p := p) i _ (AuxNs4579.of_mvpoly_lem_281 (m + 1) z ρ pl i g)) hJ'
      have := aux_mem_lem_796 (aux_le_lem_303 _) hI (algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) * A)
      convert this using 1
      ring
    refine ⟨h_step_50906, ?_⟩
    unfold aux_decl_973
    refine AuxNs4579.mem_of_prime_list_lem _ _ (aux_sym_2202 _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact aux_sym_2202 g

end aux_sym_5167.aux_sym_10058.AuxStruct12
