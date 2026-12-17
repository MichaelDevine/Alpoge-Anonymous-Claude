import Proofs.NumberField.NumberFieldMvpolyPrime3
import Proofs.WittVector.WittMvpolySubmoduleEq20
import Proofs.MvPolynomial.MvpolySubmoduleRingHomMem

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032.Over
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

open aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs5316 in
theorem aux_lem_24574 [AuxNs32] : AuxNs5316 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A aux_sym_2868 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (aux_sym_6157 ι κ Unit s)) l, 0 ≤ aux_sym_5845 T l := fun T l => by unfold aux_sym_5845; split_ifs <;> norm_num
  rw [← of_mvpoly_lem_58 (s := s) p ρ B, sum_lem_226 _ _ A (fun a => auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_836 κ)) a)]
  set G := ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (auxDef_12048 κ n p) (monomial B 1) with hG
  set σ := ev (aux_sym_1256.aux_sym_7932 p) (auxDef_9613 κ n) (wittMvpolyEvalDef_4 (n := n) s p ρ) with hσ
  set y := mvpolyDef_76 (s := s) (k := k) n z ρ pl with hy
  have aux_sym_8921 : ∀ a ∈ G.support, aux_sym_377 p (aux_sym_5845 (Finset.univ : Finset (Bool × κ))) a = aux_sym_377 p 1 B := fun a ha => by
    have e1 : aux_sym_377 p (1 : κ → ℝ) B = aux_sym_377 p (aux_sym_5845 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [aux_sym_5845]
    rw [e1, aux_lem_28964 (p := p) (dep := auxDef_9613 κ n) (n := n) (fun _ => le_rfl) _ a,
      aux_lem_28964 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, finset_finsupp_lem_2 p B a ha]
  have h_step_50906 : ∀ S : Finset (aux_sym_87 (auxDef_9613 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ aux_sym_8139 p (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := finset_mem_of_mvpoly_lem (s := s) p hn hk ρ hρ a
      rw [aux_sym_8921 a (hS ha)] at h1
      have h2 := aux_sym_3570 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact aux_iff_lem_1151.2 fun b hb => (aux_sym_6919.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_836 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        submoduleComapDef (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p) (y (.inl ()))
          (aux_sym_5845 (aux_sym_7994 (ι := ι) (φ := Unit) (s := s) κ)) (auxDef_12410 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, aux_eq_lem_5123]
    refine Submodule.sum_mem _ fun a ha => ?_
    have aux_sym_2090 := (Finset.mem_filter.1 ha).2
    have h1 := mem_of_mvpoly_lem_92 (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ submoduleDef_80 p (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p)
        (aux_sym_5845 (aux_sym_7994 (ι := ι) (φ := Unit) (s := s) κ)) (auxDef_12410 k s * N) :=
      aux_iff_lem_549.2 fun b hb => aux_sym_2090.trans_le (aux_iff_lem_1923.1 h1 b hb)
    have h3 := aux_mem_lem_1528 h2 (aux_iff_lem_1923.2 fun b _ => aux_le_lem_931 (hω _) b : A ∈ submoduleDef_52 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_step_27836 : ∀ g : ι → Fin (aux_sym_1120 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_836 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        submoduleComapDef (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p) (y (.inr (.inr (i, g))))
          (aux_sym_5845 (aux_sym_6772 (ι := ι) (φ := Unit) κ i)) (2 * auxDef_12410 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨aux_sym_4153, aux_sym_2090⟩ := Finset.mem_filter.1 ha
    have hsplit : aux_sym_377 p (aux_sym_5845 (Finset.univ : Finset (Bool × κ))) a =
        aux_sym_377 p (aux_sym_5845 (aux_sym_836 κ)) a + aux_sym_377 p (aux_sym_5845 (aux_sym_2899 κ)) a := by
      rw [← aux_eq_lem_6948]; congr 1; funext aux_sym_10091
      rcases aux_sym_10091 with ⟨b, c⟩; cases b <;> simp [aux_sym_5845, aux_sym_836, aux_sym_2899]
    have hE : 2 * auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_2899 κ)) a := by
      have := aux_sym_8921 a aux_sym_4153; push Not at aux_sym_2090; linarith
    have h1 := mem_of_mvpoly_lem_16 (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ submoduleComapDef (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p) (y (.inr (.inr (i, g))))
        (aux_sym_5845 (aux_sym_6772 (ι := ι) (φ := Unit) κ i)) (2 * auxDef_12410 k s * N) :=
      Submodule.mem_comap.2 (aux_iff_lem_549.2 fun b hb => hE.trans_le (aux_iff_lem_1923.1 h1 b hb))
    have h3 := aux_mem_lem_796 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold auxDef_8905
  refine ⟨add_mem (h_step_50906 _ (Finset.filter_subset _ _)) (h_step_50906 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submoduleDef_144 p (aux_sym_2524 ι κ Unit n s) N y (aux_decl_973 κ n i) ⊔ submoduleDef_144 p (aux_sym_2524 ι κ Unit n s) N y (aux_sym_5747 κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, h_step_50906 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, h_step_50906 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold aux_decl_973
  refine mem_of_prime_list_lem p _ N y _ _ (h_step_27836 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_step_27836 _

open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845 (aux_mem_lem_966 aux_le_lem_303) in
theorem aux_lem_9002 [AuxNs32] : AuxNs4579 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A aux_sym_7604 aux_sym_2868 _ hC hA hN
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
    have hB := WittMvpolyNs20.mem_of_finset_lem_38 (AuxStruct12.AuxNs4579.aux_le_lem_5831 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (WittMvpolyNs20.finset_lem_16 (p := p) i) (aux_mem_lem_2196 J hC)
    have hH := WittMvpolyNs20.mem_of_finset_lem_37 (AuxStruct12.AuxNs4579.aux_le_lem_5831 (ι := ι) (κ := κ) (s := s))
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
    have hB := WittMvpolyNs20.mem_of_finset_lem_38 (AuxStruct12.AuxNs4579.aux_le_lem_5831 (ι := ι) (κ := κ) (s := s)) le_rfl
      (WittMvpolyNs20.aux_lem_20654 (p := p) hi') (aux_mem_lem_2196 J hC)
    have hH := WittMvpolyNs20.mem_of_finset_lem_37 (AuxStruct12.AuxNs4579.aux_le_lem_5831 (ι := ι) (κ := κ) (s := s))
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
      have hI := WittMvpolyNs20.mem_of_finset_lem_19 (AuxStruct12.AuxNs4579.aux_le_lem_5831 (ι := ι) (κ := κ) (s := s))
        (AuxStruct12.AuxNs4579.aux_lem_9305 (p := p) i _ (AuxStruct12.AuxNs4579.of_mvpoly_lem_281 (m + 1) z ρ pl i g)) hJ'
      have := aux_mem_lem_796 (aux_le_lem_303 _) hI (algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) * A)
      convert this using 1
      ring
    refine ⟨h_step_50906, ?_⟩
    unfold aux_decl_973
    refine AuxStruct12.AuxNs4579.mem_of_prime_list_lem _ _ (aux_sym_2202 _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact aux_sym_2202 _

end aux_sym_5167.aux_sym_10514.AuxNs3032.Over
