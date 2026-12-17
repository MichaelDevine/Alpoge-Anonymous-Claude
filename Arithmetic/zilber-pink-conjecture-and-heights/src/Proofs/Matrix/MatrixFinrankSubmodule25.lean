import Proofs.MvPolynomial.MvpolyMatrixFinrankEqZero5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_4503
open Matrix Module aux_sym_6671.AuxStruct54
open aux_sym_9078.F (aux_sym_4243 aux_sym_4418)
open aux_sym_6671.L (aux_lem_8125)
open aux_sym_6671.aux_sym_122 (subset_of_subgroup_lem_4 aux_mem_lem_1481 aux_eq_lem_15017)

theorem aux_lem_22942 {n : ℕ} {N : ℤ} (A : aux_sym_5046 n ℤ) {w : aux_sym_3583 n ℤ} (h : ∀ j, N ∣ w j) (i : Fin n) : N ∣ (A *ᵥ w) i := by
  unfold mulVec dotProduct
  exact Finset.dvd_sum fun j _ => (h j).mul_left _

theorem aux_sym_1626 (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_3939 : F.compactDef_3) {D : AuxStruct54} {U V : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ} (ht : D.AuxNs458 U y)
    (hn : D.aux_sym_5787 V x) (s : D.aux_sym_179 U y ⊆ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 V x)) (r : finrank ℚ V ≤ finrank ℚ U) :
    ∃ γ ∈ D.aux_sym_5807 3, V.map (aux_sym_5088 γ).mulVecLin = U ∧ aux_sym_47 γ '' D.aux_sym_179 V x = D.aux_sym_179 U y := by
  obtain ⟨γ, a, h⟩ := (aux_sym_3939 D V x hn).2 3 U y ht.1 s
  obtain ⟨b, e, -⟩ := aux_sym_122.aux_sym_79 aux_lem_8125 aux_sym_6849 (aux_decl_416 a) hn
  rw [e] at h
  obtain rfl := Submodule.eq_of_le_of_finrank_le (((aux_sym_5655 D U y).2 ht).2.2 _ _ b h) ((aux_eq_lem_9246 γ V).le.trans r)
  exact ⟨γ, a, rfl, e.trans (aux_eq_lem_15017 (h (aux_mem_lem_1481 ht.1.1)).2).symm⟩

theorem aux_sym_1771 (base : auxDef_369) (alg : auxDef_9491) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_3939 : F.compactDef_3) (c2 : F.aux_sym_2246) (k : K)
    (m0 : aux_sym_67) (tr : auxDef_10878) (aux_sym_10046 : aux_sym_8862) (aux_sym_6327 : aux_sym_10324) : aux_sym_9258 := by
  intro D T σ y y' u U co m ht
  have rk : ∀ {σ a b u} {V V' : aux_sym_5898 D.n}, T.AuxNs1714 σ a b u → AuxNs339 u V V' → finrank ℚ V ≤ finrank ℚ V' := fun m c =>
    let ⟨_, w, _⟩ := (m0 D T _ _ _ _ m).1; (k D _ _ w _ _ c).1
  obtain ⟨U', ht', r, d, aux_sym_10976⟩ : ∃ U', D.AuxNs458 U' y' ∧ finrank ℚ U' = finrank ℚ U ∧ D.aux_sym_5355 U' y' = D.aux_sym_5355 U y ∧
      T.auxDef_10551 σ u (D.aux_sym_179 U y) (D.aux_sym_179 U' y') := by
    obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
    obtain ⟨u', m', fl⟩ := aux_decl_16 m0 m
    obtain ⟨U₁, x₁, _, _, t₁, -, m₁, k₁, s₁⟩ := aux_sym_6327 D T σ.symm y' y u' U y co m' ht
    obtain ⟨U₂, x₂, _, _, t₂, -, m₂, k₂, s₂⟩ := aux_sym_6327 D T σ y y' u U₁ x₁ co m t₁
    have z := alg D 3 _ θ 𝒯 three_pos dvd_rfl b U y ht.1
    have z₁ := alg D 3 _ θ 𝒯 three_pos dvd_rfl b U₁ x₁ t₁.1
    have ch := (tr D 3 _ θ 𝒯 three_pos dvd_rfl b T _ _ _ _ co m' _ z₁.1.1).2.2.2
    rw [← fl 3 three_pos] at s₁ ch
    have s₀ : aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y) ⊆ aux_sym_4418 (flip (T.aux_sym_2561 σ u 3)) (aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U₁ x₁)) := fun p a =>
      (T.tot 3 σ y y' u three_pos dvd_rfl m p (aux_sym_4359 z.1.1 a)).imp fun _ r => ⟨s₁ ⟨p, a, r⟩, r⟩
    have r₁ := rk m₁ k₁
    have r₂ := rk m₂ k₂
    obtain ⟨γ, a, e₀, e⟩ := aux_sym_1626 aux_sym_5655 aux_sym_6849 aux_sym_3939 ht t₂.1 (((subset_of_subgroup_lem_4 _ _).trans s₀).trans s₂) (r₂.trans r₁)
    rw [← aux_eq_lem_8051 (S := D.aux_sym_179 U₂ x₂) a, e] at s₂
    rw [← s₀.antisymm s₂] at ch
    obtain ⟨δ, a', h, aux_sym_10976⟩ := aux_sym_10046 D T σ y y' u U₁ x₁ _ co m t₁.1 (aux_mem_lem_1481 ht.1.1) (fun _ => And.left)
      (aux_sym_10256 D U y ht.1).2.2.2.2.2.2.2.1 fun p a => s₀ (subset_of_subgroup_lem_4 _ _ a)
    obtain ⟨c, e', d, -, t⟩ := aux_sym_6849 D D _ U₁ x₁ ((aux_lem_8125 D 3).2 δ (aux_decl_416 a')) t₁.1
    rw [← aux_sym_122.aux_eq_lem_9447, e'] at h aux_sym_10976
    exact ⟨_, ((aux_sym_5655 D _ _).2 (t t₁)).1 y' h, (aux_eq_lem_9246 δ U₁).trans (r₁.antisymm (e₀ ▸ (aux_eq_lem_9246 γ U₂).trans_le r₂)),
      ((aux_sym_5791 D _ _ c).1 y' h).2.trans (d.trans (z₁.2.symm.trans ((congrArg sSup ch.symm).trans z.2))), aux_eq_lem_15017 h.2 ▸ aux_sym_10976⟩
  refine ⟨U', ht', ?_, r, d, fun x a => ?_⟩
  · obtain ⟨V, x'', x, v, t, hg, m₂, k₂, s⟩ := aux_sym_6327 D T σ y y' u U' y' co m ht'
    obtain ⟨γ, a, rfl, e⟩ := aux_sym_1626 aux_sym_5655 aux_sym_6849 aux_sym_3939 ht t.1 (fun p a => let ⟨q, b, r⟩ := aux_sym_10976 3 three_pos p a
      s ⟨q, subset_of_subgroup_lem_4 _ _ b, r⟩) ((rk m₂ k₂).trans r.le)
    rintro N p A ⟨s, s1, s2⟩
    obtain ⟨_, b, w, m₁, c⟩ := aux_sym_10976 N p _ (e.subset ⟨x'', aux_mem_lem_1481 t.1.1, rfl⟩)
    obtain ⟨β, a', rfl, c'⟩ := (m0 D T σ x'' x v m₂).2.1 γ a _ w m₁
    obtain ⟨B, aux_sym_8407, aux_sym_6691⟩ := k₂ N p (γ⁻¹.1 *ᵥ A) (by
      rwa [aux_sym_122.aux_eq_lem_11509, ← s2, mulVecLin_apply, mulVec_mulVec, aux_sym_5088, (L.aux_eq_lem_10532 γ).2, one_mulVec])
    refine ⟨β.1 *ᵥ B, (c2 D U' y' β a' ht' (hg.2 β a' b)).1.le ⟨_, aux_sym_8407, (aux_sym_122.aux_eq_lem_11509 _ B).symm⟩, fun i => ?_⟩
    have := dvd_add (aux_lem_32960 (aux_lem_30736 (aux_sym_6724 (aux_lem_4726 c) aux_sym_6933) (c' N p)) (γ⁻¹.1 *ᵥ A) i)
      (aux_lem_22942 β.1 aux_sym_6691 i)
    rwa [mulVec_mulVec, Units.mul_inv_cancel_right, ← Pi.add_apply, mulVec_sub, ← mulVec_mulVec, sub_add_sub_cancel] at this
  obtain ⟨q, -, v, m₀, -⟩ := aux_sym_10976 1 one_pos x a
  obtain ⟨Y, -, h⟩ := aux_sym_9078.aux_sym_918.aux_sym_10126 ((aux_sym_3939 D U' y' ht'.1).1 {q} (Set.singleton_subset_iff.2 (T.wf _ _ _ _ m₀).2.1)
    isCompact_singleton) (fun Y n => ∃ β ∈ D.aux_sym_5807 3, aux_sym_47 β⁻¹ '' D.aux_sym_179 U' y' = Y ∧ aux_sym_47 β q ∈ D.aux_sym_179 U' y' ∧ aux_sym_2711 n (β.1 * v n) (u n))
    (fun Y n n' p d ⟨β, a, e, b, c⟩ => ⟨β, a, e, b, aux_lem_30736 (aux_sym_6724 aux_sym_6933 ((T.wf _ _ _ _ m₀).2.2.2.1 n n' p d))
      (aux_lem_30736 (aux_sym_9260 d c) (aux_lem_4726 ((T.wf _ _ _ _ m).2.2.2.1 n n' p d)))⟩) fun n p => by
      obtain ⟨z, b, w, m₁, c⟩ := aux_sym_10976 n p x a
      obtain ⟨β, a', rfl, c'⟩ := (m0 D T σ x q v m₀).2.1 1 (one_mem _) z w (by rwa [aux_sym_122.aux_sym_324])
      exact ⟨_, ⟨⟨β⁻¹, aux_decl_416 (inv_mem a'), rfl⟩, q, ⟨_, b, aux_eq_lem_2164 β q⟩, rfl⟩, β, a', rfl, b,
        aux_lem_30736 (aux_lem_4726 (c' n p)) (by rwa [Units.val_one, mul_one])⟩
  obtain ⟨β, a', e, b, -⟩ := h 1 one_pos
  refine ⟨_, b, _, ((m0 D T σ x q v m₀).2.2.1 β a').1, fun N p => ?_⟩
  obtain ⟨β', a'', e', -, c⟩ := h N p
  have := aux_sym_6724 (aux_sym_6933 (A := (β * β'⁻¹).1)) c
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel_right] at this
  exact ⟨_, mul_mem a' (inv_mem a''), by rw [L.aux_sym_10662, e', aux_eq_lem_12731 e], this⟩

end aux_sym_6671.aux_sym_2902.aux_sym_4503
