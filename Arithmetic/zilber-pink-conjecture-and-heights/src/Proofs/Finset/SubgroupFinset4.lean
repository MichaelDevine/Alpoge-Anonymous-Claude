import Proofs.MvPolynomial.MvpolyMatrixSubmodule78
import Proofs.Matrix.MatrixSubgroupComplex13

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6148.AuxNs2754
open aux_sym_6671 aux_sym_6671.AuxStruct23 Set Pointwise aux_sym_4729.B.aux_sym_6119
attribute [local instance] aux_sym_9440

theorem aux_sym_5190 (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_4243 : auxDef_12162) (fr : auxDef_9268) (aux_sym_1793 : B.aux_sym_7322) (aux_sym_10648 : B.subgroupDef_37) : auxDef_1590 :=
    fun D M s r θ ζ b₀ b C C' κ M0 aux_sym_7414 aux_sym_1403 ge hb h_step_15108 fs hC Γ aux_sym_9982 V aux_sym_3836 r' Θ δ d e K e0 fg _ co aux_sym_3549 => by
  classical
  have g1 : Γ ≤ D.aux_sym_5807 1 := fun γ g => aux_mem_lem_1826 lv (aux_sym_9982.1 γ g)
  obtain ⟨Λ, l1, aux_sym_1247, aux_sym_2187, aux_sym_3490⟩ := aux_sym_10405 (Λ := D.aux_sym_5807 M) g1 (fun _ u => aux_mem_lem_1826 lv (aux_decl_416 lv u)) (aux_sym_2804 lv)
  obtain ⟨T, t1, t2⟩ := aux_sym_9982.2
  obtain ⟨-, T', h_step_20771, h_step_41731⟩ := aux_sym_4729.F.index (D := D) lv M0
  obtain ⟨N, U, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := aux_sym_216 (H := D.aux_sym_5807 1) (fun γ g => t2 γ (aux_decl_416 lv g)) fun γ g => h_step_41731 γ (aux_decl_416 lv g)
  have i : AuxNs73 D.L D.y₀ N b := ⟨fun γ g => aux_sym_9982.1 γ (n1 g), U, aux_sym_9071.trans ((Nat.factorial_le (Nat.mul_le_mul t1 h_step_20771)).trans (by omega)),
    fun γ g => aux_sym_9878 γ (aux_mem_lem_1826 lv g)⟩
  obtain ⟨P, -, p⟩ := aux_sym_626 lv aux_sym_4243 aux_sym_1793 aux_sym_10648 i aux_sym_9982 n1 aux_sym_1186
  obtain ⟨Q, aux_sym_1323, q⟩ := aux_sym_626 lv aux_sym_4243 aux_sym_1793 aux_sym_10648 i (R := s) ⟨fun γ g => aux_decl_416 lv (aux_sym_2187 g), T, t1, fun γ g => (t2 γ g).imp fun _ u => ⟨u.1, l1 u.2⟩⟩
    (n1.trans l1) aux_sym_1186
  obtain ⟨ι, _, o, aux_sym_9003, -, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩ := card_le_lem_244 (Λ := D.aux_sym_5807 M) fun γ g => t2 γ (aux_decl_416 lv g)
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := co.form
  obtain ⟨k₀, -, -, aux_sym_3657, -⟩ := aux_sym_1403.form
  have kf : ∀ i, AuxNs200 D.L D.y₀ N (s * δ) (o i • V) := fun i =>
    (q.aux_sym_5702 (q.c.km (Nat.mul_le_mul_right δ aux_sym_5336) (aux_lem_2824 (fun i => aux_sym_1246 (le_inf n1 aux_sym_6544) (aux_sym_5555 i)) aux_sym_3549))).1 _ (aux_sym_1247 (aux_sym_6212 i))
  have aux_sym_6371 := p.inv aux_sym_3836
  have aux_sym_6996 : ∀ m, aux_sym_6407 Λ (finsetIUnionIInterDef (o · • V) m) ⊆ finsetIUnionIInterDef (o · • V) m := by
    rintro m _ ⟨μ, u, x, h, rfl⟩
    refine aux_mem_lem_1916 (fun i i' => (o i')⁻¹ * (μ * o i) ∈ Γ) (fun i w => ?_) (fun i₁ i₂ i' a c => aux_sym_4882 _ _ ?_) h
    · obtain ⟨β, a, γ, c, z⟩ := aux_sym_3490 _ (mul_mem u (aux_sym_1247 (aux_sym_6212 i)))
      obtain ⟨i', v⟩ := aux_sym_2337 β a
      have v' : (o i')⁻¹ * (μ * o i) ∈ Γ := by rw [z, ← mul_assoc]; exact mul_mem v c
      exact ⟨i', v', by rw [← aux_eq_lem_17 aux_sym_6371 v', mul_smul]; exact smul_mem_smul_set w⟩
    · simpa [mul_assoc] using mul_mem (inv_mem a) c
  have aux_sym_3750 := fun m (h : m ∈ Finset.Icc 1 s) =>
    have aux_sym_5271 : AuxNs200 D.L D.y₀ Λ (b ^ 3 * δ) (finsetIUnionIInterDef (o · • V) m) := (aux_sym_6996 m).antisymm aux_subset_lem_210 ▸ q.c'.km (by
      rw [Finset.card_powersetCard, pow_succ b 2, mul_assoc, ← mul_assoc _ s]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right two_pos (aux_sym_9003.trans t1)))).trans (by omega)))) (q.aux_sym_5702 (card_i_union_mem_of_finset_lem fr (Finset.univ.powersetCard m) fun B u =>
          q.aux_sym_878 kf ((Finset.mem_Icc.1 h).1.trans_eq (Finset.mem_powersetCard.1 u).2.symm))).2
    fs Λ aux_sym_1247 aux_sym_2187 _ _ d e K e0 fg aux_sym_5271 fun σ f x h => by
      have aux_sym_3582 : x ∈ D.X := aux_sym_5271.elim fun _ z => (z.2.le h).1
      have m := fun i => aux_sym_9938 lv (inv_mem (aux_sym_6212 i)) aux_sym_3582
      obtain ⟨x', x1, aux_sym_9368, -⟩ := co.rat σ f x aux_sym_3582
      refine ⟨x', aux_mem_lem_1916 (fun i i' => (σ ∘ ·) '' aux_decl_194 D.L D.y₀ Θ {aux_sym_47 (o i)⁻¹ x} = aux_decl_194 D.L D.y₀ Θ {aux_sym_47 (o i')⁻¹ x'}) (fun i w => ?_)
        (fun i₁ i₂ i' a c => ?_) h, aux_sym_9368⟩
      · obtain ⟨y', aux_sym_2778, y2, h_step_28263⟩ := co.rat σ f _ (m i)
        obtain ⟨β, a, rfl⟩ := aux_sym_1403.sep y' aux_sym_2778 x' x1 (y2.symm.trans ((congrArg _ (aux_eq_lem_4531 lv aux_sym_3657 le_rfl (inv_mem (aux_sym_6212 i)) x)).trans aux_sym_9368))
        obtain ⟨i', c⟩ := aux_sym_2337 β a
        refine ⟨i', h_step_28263.trans ?_, ?_⟩
        · rw [← aux_sym_10662]
          exact (aux_eq_lem_4531 lv aux_sym_5555 inf_le_right (Subgroup.mem_inf.2 ⟨c, mul_mem (inv_mem (aux_sym_6212 i')) a⟩) y').symm
        · rw [← aux_eq_lem_17 aux_sym_6371 c]
          exact smul_mem_smul_set (mem_of_ring_hom_complex_lem_24 aux_sym_3549 f (mem_smul_set_iff_inv_smul_mem.1 w) aux_sym_2778 h_step_28263)
      obtain ⟨ε, a1, a2⟩ := co.sep _ (m i₁) _ (m i₂) (image_injective.2 σ.injective.comp_left (a.trans c.symm))
      rw [Subgroup.mem_inf] at a1
      have : o i₂ * (ε * (o i₁)⁻¹) = 1 := congrArg Subtype.val (aux_sym_10665.P.aux_decl_202 lv aux_sym_7414 aux_sym_3582 ⟨_, mul_mem (aux_sym_6212 i₂) (mul_mem a1.2 (inv_mem (aux_sym_6212 i₁)))⟩ (by
        rw [aux_sym_10662, aux_sym_10662, ← a2]; exact smul_inv_smul (o i₂) x))
      exact (aux_sym_4882 _ _ (by rw [inv_eq_of_mul_eq_one_right this, inv_mul_cancel_right]; exact a1.1)).symm
  obtain ⟨i₀, z⟩ := aux_sym_2337 1 (one_mem _)
  have a := fun W (w : W ∈ {W | auxDef_1201 D.L D.y₀ Γ V W}) => (p.lift aux_sym_3836 w).imp fun y u => And.intro u.1.1 (And.intro u.2
    ((q.opt (y := y) kf i₀ (((one_smul _ V).symm.trans (aux_eq_lem_17 aux_sym_6371 z)) ▸ u.1) aux_sym_6996).imp fun m v =>
      And.intro (Finset.mem_Icc.2 ⟨v.1, v.2.1.trans (aux_sym_9003.trans t1)⟩) v.2.2))
  have aux_sym_8407 : 1 ≤ b := by have := Nat.factorial_pos (s * M ^ D.n ^ 2); omega
  have aux_sym_6691 : s ≤ b := (Nat.le_mul_of_pos_left s (Nat.two_pow_pos s)).trans (by omega)
  have c1 : ∀ e, (b : ℝ) ^ 2 * C (b ^ 3 * δ) e ≤ C' δ e := fun e => by exact_mod_cast hC δ e
  have c2 : (1 : ℝ) ≤ b := by exact_mod_cast aux_sym_8407
  have aux_sym_10146 : 0 ≤ C (b ^ 3 * δ) e * (d : ℝ) ^ (1 / (e : ℝ)) := by positivity
  have aux_sym_10046 := (mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (c1 e) (Real.rpow_nonneg d.cast_nonneg (1 / (e : ℝ))))
  obtain ⟨f1, f2⟩ := q.aux_sym_4293 a fun m h => ⟨(aux_sym_3750 m h).1, Nat.le_floor (aux_sym_3750 m h).2.1⟩
  refine ⟨f1, le_trans ?_ aux_sym_10046, fun W w => ?_⟩
  · refine (Nat.cast_le.2 (f2.trans (Nat.mul_le_mul aux_sym_6691 (Nat.mul_le_mul_right _ aux_sym_1323)))).trans ?_
    rw [← mul_assoc, ← pow_two, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le aux_sym_10146) (by positivity)
  obtain ⟨y, u, rfl, m, h, w'⟩ := a W w
  obtain ⟨⟨_, ⟨𝒢, aux_sym_7014, rfl⟩, aux_sym_619⟩, _, s1, A, a1, a2, rfl⟩ := (aux_sym_3750 m h).2.2 _ w'
  obtain ⟨-, -, aux_sym_9323, -, le⟩ := aux_sym_1793 D N (aux_sym_4329 i)
  obtain ⟨S₀, s0⟩ := le y u
  obtain ⟨_, _, -, x, ne, -⟩ := u.2.1.mono (aux_subset_lem_210.trans s1.1.2)
  obtain ⟨t, aux_sym_9222, rfl⟩ := q.aux_sym_79 (aux_sym_9323 _ s0.1.1) (aux_sym_9323 _ ⟨_, a2, ⟨x, ne⟩, rfl⟩) (((q.aux_sym_218 u s0).unique s1).trans (aux_lem_19605 (n1.trans l1) _).symm)
  obtain ⟨t', u1, aux_sym_8753, aux_sym_10939⟩ := aux_le_lem_2805 lv ge aux_sym_9982 (aux_sym_2187 (q.t t aux_sym_9222))
  refine ⟨⟨_, ⟨𝒢, fun P m => ⟨(aux_sym_7014 P m).1.trans ((le_mul_of_one_le_left aux_sym_10146 (one_le_pow₀ c2)).trans aux_sym_10046), (aux_sym_7014 P m).2⟩, rfl⟩,
    q.comp p u l1 (fun Y c g => ?_) aux_sym_619⟩, _, p.aux_sym_218 u s0, ?_⟩
  · rintro _ ⟨μ, v₀, x, j, rfl⟩
    obtain ⟨β, v, γ, v', rfl⟩ := aux_sym_3490 μ v₀
    have := g (p.inv c ⟨γ, v', x, j, rfl⟩)
    rw [mul_smul]
    exact ⟨aux_sym_9938 lv v this.1, fun P m x w => this.2 P m x ((aux_eq_lem_4531 lv aux_sym_3657 le_rfl v _).le w)⟩
  refine Eq.subst (motive := submoduleDef_86 D.L D.y₀ Γ _) ((aux_sym_2610 aux_sym_10939).symm.trans ((congrArg (aux_sym_6407 Γ) (smul_smul (t * t'⁻¹) t' _)).trans ?_))
    (submodule_lem_27 lv u1 aux_sym_8753 a1 a2 ?_)
  · rw [inv_mul_cancel_right]
    exact ((congrArg (aux_sym_1032 Γ) (aux_eq_lem_16542 aux_sym_1186 (aux_sym_2187 (q.t t aux_sym_9222)) _)).trans (aux_lem_19605 n1 _)).symm
  have n : D.n * (D.n * b₀ + 1) ^ s ≤ (b ^ 2) ^ κ := by
    refine le_trans ?_ ((Nat.le_self_pow two_ne_zero b).trans (Nat.le_self_pow h_step_15108.ne' _))
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) s)).trans ((pow_succ' (D.n * b₀ + D.n + 1) s).ge.trans (by omega))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show _ ≤ ((b : ℝ) ^ 2) ^ κ by exact_mod_cast n) (by positivity)).trans ?_
  rw [← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (c1 1) d.cast_nonneg) κ
end aux_sym_4729.AuxNs6148.AuxNs2754
