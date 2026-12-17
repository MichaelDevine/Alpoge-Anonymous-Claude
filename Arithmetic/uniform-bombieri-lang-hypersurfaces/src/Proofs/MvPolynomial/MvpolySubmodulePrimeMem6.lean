import Proofs.MvPolynomial.MvpolyPrimeLog
import Proofs.WittVector.WittMvpolySubmoduleEq22
import Proofs.WittVector.WittMvpolySubmodule48
import Proofs.WittVector.WittMvpolySubmodule9

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs302
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

private theorem mem_of_prime_list_lem_2 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N} (x₀ : aux_sym_7815 (AuxNs4792 ι V)) (l : List (aux_sym_7815 (AuxNs4792 ι V)))
    (h0 : q ∈ aux_sym_5434 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ aux_sym_5434 p dep N y w) : q ∈ aux_sym_5434 p dep N y (aux_sym_7815.listDef_3 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ aux_sym_5434 p dep N y a ⊓ aux_sym_5434 p dep N y (aux_sym_7815.listDef_3 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

private theorem aux_le_lem_64 {ι κ φ : Type} {m s : ℕ} : ∀ t, aux_sym_2524 ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold aux_sym_2524
  split <;> omega

open WittMvpolyNs7 in
theorem aux_lem_16457 : mvpolyPrimeCardDef_3 := by
  intro h_step_29002 ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A aux_sym_2868 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (aux_sym_6157 ι κ φ s)) l, 0 ≤ aux_sym_5845 T l := fun T l => by unfold aux_sym_5845; split_ifs <;> norm_num
  have aux_sym_3024 : ∀ v l, aux_sym_5721 (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ aux_sym_2524 ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (aux_le_lem_7780 hn l))
  rw [← aeval_of_mvpoly_lem_80 p ρ B, sum_lem_226 _ _ A (fun a => auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_990 κ)) a)]
  set G := ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (aux_sym_8658 κ n p) (monomial B 1) with hG
  set σ := ev (aux_sym_1256.aux_sym_7932 p) (auxDef_536 κ n) (mvpolyAevalDef_35 (n := n) φ s p ρ) with hσ
  have aux_sym_8921 : ∀ a ∈ G.support, aux_sym_377 p (aux_sym_5845 (Finset.univ : Finset (Bool × κ))) a = aux_sym_377 p 1 B := fun a ha => by
    have e1 : aux_sym_377 p (1 : κ → ℝ) B = aux_sym_377 p (aux_sym_5845 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [aux_sym_5845]
    rw [e1, finsupp_eq_of_finset_lem_4 (p := p) (dep := auxDef_536 κ n) (n := n) (fun _ => le_rfl) _ a,
      finsupp_eq_of_finset_lem_4 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, finset_finsupp_lem p B a ha]
  have h_step_50906 : ∀ S : Finset (aux_sym_87 (auxDef_536 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ aux_sym_8139 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := finset_mem_of_mvpoly_lem_2 (φ := φ) (s := s) p hn hk ρ hρ a
      rw [aux_sym_8921 a (hS ha)] at h1
      have h2 := aux_sym_3570 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact aux_iff_lem_1151.2 fun b hb => (aux_sym_6919.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_990 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      submoduleComapDef (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (y' (.inl ())))
        (aux_sym_5845 (aux_sym_7994 (ι := ι) (φ := φ) (s := s) κ)) (auxDef_12410 k s * N) := by
    refine h_step_29002 p (aux_sym_2524 ι κ φ n s) (aux_sym_5721 (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (auxDef_12410 k s * N)
      (fun l _ => aux_sym_3024 _ l) subset_rfl ?_
    have h0 : wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_5721 (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [wittDef_21, aux_sym_5721]
    rw [h0, aux_eq_lem_5123]
    refine Submodule.sum_mem _ fun a ha => ?_
    have aux_sym_2090 := (Finset.mem_filter.1 ha).2
    have h1 := mem_of_mvpoly_lem_44 (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ submoduleDef_80 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p)
        (aux_sym_5845 (aux_sym_7994 (ι := ι) (φ := φ) (s := s) κ)) (auxDef_12410 k s * N) :=
      aux_iff_lem_549.2 fun b hb => aux_sym_2090.trans_le (aux_iff_lem_1923.1 h1 b hb)
    have h3 := aux_mem_lem_1528 h2 (aux_iff_lem_1923.2 fun b _ => aux_le_lem_931 (hω _) b : A ∈ submoduleDef_52 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_step_27836 : ∀ g : ι → Fin (aux_sym_1120 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_990 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        submoduleComapDef (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (y' (.inr (.inr (i, g)))))
          (aux_sym_5845 (aux_sym_6772 (ι := ι) (φ := φ) κ i)) (2 * auxDef_12410 k s * N) := by
    intro g
    refine h_step_29002 p (aux_sym_2524 ι κ φ n s) (aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * auxDef_12410 k s * N) (fun l _ => aux_sym_3024 _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨aux_sym_4153, aux_sym_2090⟩ := Finset.mem_filter.1 ha
    have hsplit : aux_sym_377 p (aux_sym_5845 (Finset.univ : Finset (Bool × κ))) a =
        aux_sym_377 p (aux_sym_5845 (aux_sym_990 κ)) a + aux_sym_377 p (aux_sym_5845 (aux_sym_991 κ)) a := by
      rw [← aux_eq_lem_11231]; congr 1; funext aux_sym_10091
      rcases aux_sym_10091 with ⟨b, c⟩; cases b <;> simp [aux_sym_5845, aux_sym_990, aux_sym_991]
    have hE : 2 * auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_991 κ)) a := by
      have := aux_sym_8921 a aux_sym_4153; push_neg at aux_sym_2090; linarith
    have h1 := mem_of_mvpoly_lem_103 (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ submoduleComapDef (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p)
        (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (aux_sym_5845 (aux_sym_6772 (ι := ι) (φ := φ) κ i)) (2 * auxDef_12410 k s * N) :=
      Submodule.mem_comap.2 (aux_iff_lem_549.2 fun b hb => hE.trans_le (aux_iff_lem_1923.1 h1 b hb))
    have h3 := aux_mem_lem_796 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold aux_sym_5910
  refine ⟨add_mem (h_step_50906 _ (Finset.filter_subset _ _)) (h_step_50906 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y' (aux_decl_973 κ n i) ⊔ aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_5747 κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, h_step_50906 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, h_step_50906 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold aux_decl_973
  refine mem_of_prime_list_lem_4 p _ N y' _ _ (h_step_27836 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_step_27836 g

section
open AuxNs4199
open aux_sym_9762

theorem aux_lem_26961 : mvpolyPrimeCardDef_7 := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ aux_sym_10046 aux_sym_4544 _ z ρ u p _ N y' hu hy i f gg E A aux_sym_2868 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have aux_sym_6874 : ∀ v l, aux_sym_5721 (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ aux_sym_2524 ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold aux_sym_2524; split <;> omega))
  have aux_sym_1596 := (aux_lem_1880 ι κ φ (m + 1) s k (fun _ => 0) u p aux_sym_10046 (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : aux_sym_6157 ι κ φ s → ℤ => mvpoly_eval_mem_of_finset_lem_2 (p := p) (m := m) (T := aux_sym_6772 (ι := ι) (φ := φ) κ i)
    (fun l => by simp [aux_sym_6772]) y (u i f)
  generalize aux_sym_240 (κ := κ) (φ := φ) (s := s) p (m + 1) (aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at aux_sym_1596 iU ⊢
  have h0 : 0 < aux_sym_2524 ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have h_step_29210 := fun y => aux_eq_lem_2524 (p := p) (K := aux_sym_1256.aux_sym_7932 p) y _ h0
  have h_step_24996 := fun ω j => aux_mem_lem_1106 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at h_step_24996
  generalize (X (aux_sym_1010 _ h0) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) = π at h_step_29210 h_step_24996
  have h_step_8706 : π ∈ submoduleDef_45 p _ _ 1 k := by
    have := AuxNs2270.aux_mem_lem_382 (h_step_24996 1 1)
    rw [pow_one] at this
    exact aux_le_lem_3160 (by simpa using hk) this
  refine aux_iff_lem_959.1 ?_
  have aux_sym_1384 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [aux_eq_lem_7586, aux_sym_1384, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_step_34832 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have h_step_50906 : π ^ j * (U - π) ^ (E - j) * A ∈ aux_sym_8139 p (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) N :=
    AuxNs2270.aux_mem_lem_1460 (aux_sym_3570 (aux_sym_3570 (aux_mem_lem_1507 h_step_8706 j) (aux_mem_lem_1507 (Submodule.sub_mem _ aux_sym_1596 h_step_8706) _)) hA) (by
      rw [Nat.cast_sub h_step_34832]
      linarith)
  by_cases hj' : (gg + auxDef_12410 k s) * N < j
  · refine Submodule.mem_sup_right (aux_iff_lem_959.2 ⟨h_step_50906, h1f p _ _ _ _ _ _ (fun l _ => aux_sym_6874 (.inl ()) l) subset_rfl ?_⟩)
    have e : wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_5721 (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, aux_eq_lem_5123, mul_assoc]
    refine AuxNs2270.aux_mem_lem_1283 (AuxNs2270.aux_le_lem_303 _)
      (AuxNs2270.aux_mem_lem_2193 (AuxNs2270.aux_mem_lem_633 (h_step_24996 _ j)) ?_) _
    rwa [aux_sym_5845, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : aux_sym_6157 ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ submoduleComapDef (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) y)
          (aux_sym_5845 (aux_sym_6772 κ i)) (2 * auxDef_12410 k s * N) := fun y e => by
      have h1 := AuxNs2270.aux_mem_lem_633 (h_step_24996 (aux_sym_5845 (aux_sym_6772 κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, aux_sym_5845, if_pos (by simp [aux_sym_6772])] at h1
      refine aux_mem_lem_760 (AuxNs2270.aux_le_lem_303 _) ?_ ?_ _ _
      · rw [map_sub, h_step_29210, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub h_step_34832]
        linarith
    have aux_sym_7090 : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ aux_sym_7019 p (aux_sym_2524 ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (aux_sym_6772 κ i) (2 * auxDef_12410 k s))) := fun g =>
      aux_iff_lem_959.2 ⟨h_step_50906, h1f p _ _ _ _ _ _ (fun l _ => aux_sym_6874 (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [aux_sym_5721]))⟩
    refine Submodule.mem_sup_left (mem_of_list_lem_19 (aux_sym_7090 _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact aux_sym_7090 g

end

open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845 (aux_mem_lem_966 aux_le_lem_303) in
theorem aux_lem_18418 : mvpolyPrimeFinsetDef_5 := by
  intro h_step_45510 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A aux_sym_7604 aux_sym_2868 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have h_step_19844 : aux_sym_240 (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support,
        algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
          ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← WittMvpolyNs20.aux_lem_7081 (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← WittMvpolyNs20.aux_lem_14149 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      aux_decl_174 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [WittMvpolyNs20.aux_lem_4459]
  have aux_sym_8921 : ∀ J : aux_sym_87 (fun _ : ι => m + 1),
      algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        submoduleDef_45 p _ _ 1 aux_sym_7604 := by
    intro J
    have hB := WittMvpolyNs20.mem_of_finset_lem_38 (aux_le_lem_64 (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (WittMvpolyNs20.finset_lem_16 (p := p) i) (aux_mem_lem_2196 J hC)
    have hH := WittMvpolyNs20.mem_of_finset_lem_37 (aux_le_lem_64 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (WittMvpolyNs20.of_finset_lem_185 (p := p) Finset.univ i) J 1
    rw [WittMvpolyNs20.aux_lem_4459, aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845.finset_eq_lem_42] at hB
    rw [aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845.finset_eq_lem_42] at hH
    exact aux_mem_lem_966 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (aux_sym_3570 hB hH)
  have hoff : ∀ J : aux_sym_87 (fun _ : ι => m + 1), aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N → ∀ i' : Fin s, i' < i →
      algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ i')) (2 * auxDef_12410 k s * N) := by
    intro J aux_sym_5952 i' hi'
    have hB := WittMvpolyNs20.mem_of_finset_lem_38 (aux_le_lem_64 (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (WittMvpolyNs20.aux_lem_20654 (p := p) hi') (aux_mem_lem_2196 J hC)
    have hH := WittMvpolyNs20.mem_of_finset_lem_37 (aux_le_lem_64 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (WittMvpolyNs20.of_finset_lem_185 (p := p) (aux_sym_6772 κ i') i) J 1
    rw [WittMvpolyNs20.aux_lem_4459] at hB
    exact aux_mem_lem_966 (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact aux_sym_5952)
      (aux_sym_3570 hB hH)
  refine ⟨(aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter (fun J => aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
    fun J aux_sym_5952 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 aux_sym_5952).2
    exact ⟨hJ', aux_sym_8921 J, hoff J hJ'⟩
  ·
    have hsplit : aux_sym_240 (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => ¬ aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [h_step_19844, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support (fun J => aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have h_step_50906 : ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => ¬ aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        aux_sym_8139 p (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) N :=
      Submodule.sum_mem _ fun J _ => aux_iff_lem_1151.2 fun a ha => (aux_sym_6919.1 (aux_sym_3570 (aux_sym_8921 J) hA) a ha).trans_lt hN
    have aux_sym_2202 : ∀ g : ι → Fin (aux_sym_1120 ι (m + 1) s k + 1),
        ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => ¬ aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        submoduleComapDef (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p _ (y' (.inr (.inr (i, g))))) (aux_sym_5845 (aux_sym_6772 κ i))
          (2 * auxDef_12410 k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : aux_sym_5721 (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            aux_sym_5721 (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [aux_sym_5721]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J aux_sym_5952 => ?_
      have hJ' : 2 * auxDef_12410 k s * N < aux_sym_377 p 1 J := not_le.1 (Finset.mem_filter.1 aux_sym_5952).2
      have hI := WittMvpolyNs20.mem_of_finset_lem_19 (aux_le_lem_64 (ι := ι) (κ := κ) (φ := φ) (s := s))
        (WittMvpolyNs20.aux_lem_9305 (p := p) i _ hy) hJ'
      have := aux_mem_lem_796 (aux_le_lem_303 _) hI (algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) * A)
      convert this using 1
      ring
    refine ⟨h_step_50906, ?_⟩
    unfold aux_decl_973
    refine mem_of_prime_list_lem_2 _ _ (aux_sym_2202 _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact aux_sym_2202 g

end aux_sym_5167.aux_sym_10514.AuxNs302
