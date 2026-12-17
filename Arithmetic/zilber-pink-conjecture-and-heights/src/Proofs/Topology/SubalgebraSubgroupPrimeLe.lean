import Proofs.Padic.PadicSubalgebraSubgroupLt

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs3605.aux_sym_6501
open Filter Topology Finset
variable {p : ℕ} [Fact p.Prime] {S : AuxNs2746 p} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ}
theorem le_of_subgroup_finset_lem (T : S.aux_sym_6951 ζ A) {N : Subgroup S.G} (n : N ∈ S.𝒪) (s : Finset S.Λ) : (∀ w ∈ s, w ∈ A) →
    ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ w ∈ s, S.aux_sym_4831 N' w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨N, n, le_rfl, nofun⟩
  | insert w s _ ih =>
    intro h
    obtain ⟨N₁, n₁, l, q⟩ := ih fun w u => h w (mem_insert_of_mem u)
    obtain ⟨N₂, n₂, q'⟩ := (T.aux_sym_10448.2 w (h w (mem_insert_self _ _))).2
    obtain ⟨N₃, n₃, l'⟩ := (T.aux_sym_9307 N₁ n₁).2.2.1 N₂ n₂
    exact ⟨N₃, n₃, fun g u => l (l' u).1, forall_mem_insert _ _ _ |>.2 ⟨fun g u => q' g (l' u).2, fun w v g u => q w v g (l' u).1⟩⟩

theorem aux_lem_2850 : auxDef_4703 := fun aux_sym_6360 p _ S ζ A _ T N n => by
  classical
  have aux_sym_9054 := den aux_sym_6360 T.odd
  obtain ⟨m, a, b, α, h1, h2, -⟩ := T.bas N n
  obtain ⟨N₀, n₀, z⟩ := T.aux_sym_4076 2⁻¹ (by norm_num)
  obtain ⟨N₁, n₁, l₁⟩ := (T.aux_sym_9307 N n).2.2.1 N₀ n₀
  have ha := fun i => h1 (a i) (.inr ⟨i, .inl rfl⟩)
  have hb := fun i => h1 (b i) (.inr ⟨i, .inr rfl⟩)
  obtain ⟨N', n', l, q⟩ := le_of_subgroup_finset_lem T n₁ (univ.image a ∪ univ.image b) fun w u => by
    rcases mem_union.1 u with u | u <;> obtain ⟨i, -, rfl⟩ := mem_image.1 u
    exacts [(ha i).1, (hb i).1]
  obtain ⟨_, t1, t2, aux_sym_9222⟩ := norm_sum_le_lem_24 T n
  refine ⟨N', n', fun g u => (l₁ (l u)).1, fun γ u z0 x f => ?_⟩
  have aux_sym_7014 : ‖S.z γ‖ < 1 := (z γ (l₁ (l u)).2).trans_lt (by norm_num)
  have aux_sym_4055 : ∀ i, S.a γ (a i) = a i := fun i => q _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))) γ u
  have aux_sym_5581 : ∀ i, S.a γ (b i) = b i := fun i => q _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))) γ u
  have e : x = ∑ i, a i * aux_sym_79 N (b i * x) := by
    simp only [t1, mul_sum, map_mul, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, fun c : S.χ.ker ⧸ N.subgroupOf S.χ.ker => h2 _ c.out.2]
    have k : ∀ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, c.out.1 ∈ N ↔ ((1 : S.χ.ker) : _ ⧸ N.subgroupOf S.χ.ker) = c := fun c => by
      conv_rhs => rw [← c.out_eq', ← QuotientGroup.mk, QuotientGroup.eq, inv_one, one_mul]
      rfl
    simp only [k, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    rw [aux_eq_lem_12 f]
    exact (aux_decl_362 x).symm
  have f' := fun i => aux_sym_9222 _ (aux_lem_2277 (hb i).2.1 f)
  refine ⟨?_, fun h => ?_, fun h g v w => aux_sym_35 T aux_sym_9054 aux_sym_7014 z0 (.inl n) (l₁ (l u)).1 f h v w⟩
  · choose c y c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 using fun i => aux_sym_162 T aux_sym_9054 aux_sym_7014 z0 (f' i).1
    have k : ∀ c : Fin m → S.Λ, (∀ i, ‖c i‖ ≤ p ^ 3 * ‖aux_sym_79 N (b i * x)‖) → ‖∑ i, a i * c i‖ ≤ p ^ 5 * ‖x‖ := fun c h =>
      aux_sym_6700 (by positivity) fun i => (norm_mul_le _ _).trans ((mul_le_mul (ha i).2.2 ((h i).trans (mul_le_mul_of_nonneg_left
        ((t2 _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb i).2.2 (norm_nonneg _)))) (by positivity)))
        (norm_nonneg _) aux_decl_421.le).trans_eq (by ring))
    refine ⟨_, _, fun g v => (map_sum _ _ _).trans (sum_congr rfl fun i _ => aux_lem_2277 (ha i).2.1 (fun g v => c1 i g v.2) g v),
      (map_sum _ _ _).trans (sum_congr rfl fun i _ => by rw [map_mul, aux_sym_4055, c2]), e.trans ?_, k c aux_sym_10046, k y aux_sym_4544⟩
    rw [map_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [aux_sym_10146 i, map_mul, aux_sym_4055]; ring
  · have g1 : S.aux_sym_4831 (N ⊓ S.χ.ker) (S.a γ x - x) := fun g v => by
      rw [map_sub, f g v, ← aux_decl_43, show g * γ = γ * (γ⁻¹ * g * γ) by group, aux_decl_43,
        f _ ⟨(T.aux_sym_9307 N n).1.conj_mem' _ v.1 _, (MonoidHom.normal_ker _).conj_mem' _ v.2 _⟩]
    have k : ∀ i, S.a γ (aux_sym_79 N (b i * x)) - aux_sym_79 N (b i * x) = aux_sym_79 N (b i * (S.a γ x - x)) := fun i => by
      rw [(f' i).2 γ (l₁ (l u)).1, map_mul, aux_sym_5581, t1, t1, t1, ← sum_sub_distrib]
      simp only [mul_sub, map_sub]
    rw [e, map_sum]
    exact sum_congr rfl fun i _ => by
      rw [map_mul, aux_sym_4055, aux_sym_9019 T aux_sym_9054 aux_sym_7014 z0 (f' i).1 (by rw [k, (aux_sym_9222 _ (aux_lem_2277 (hb i).2.1 g1)).2 γ (l₁ (l u)).1, map_mul, aux_sym_5581, h])]

end aux_sym_6671.AuxNs3605.aux_sym_6501
