import Proofs.Polynomial.PolyMatrixFinrankEqZero
import Proofs.Measure.MeasureIntegrableIntegral114

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs3411
open Matrix NormedSpace AuxStruct26 aux_sym_6671.L aux_sym_6671.aux_sym_2962.AuxNs4467 Module
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 aux_sym_11009 Pair aux_sym_8415 aux_sym_2678)
open aux_sym_10278 (aux_sym_8639 AuxStruct249)
open aux_sym_10278.A
open AuxNs502 (aux_sym_6806 aux_iff_lem_1028 finrank_eq_lem_48 aux_decl_292 aux_sym_8248 norm_exp_mem_of_subalgebra_lem aeval_mem_of_poly_subalgebra_lem)

variable {D₀ : AuxStruct54} {m₀ : ℕ} (ρ₀ : Fin D₀.n → aux_sym_5046 m₀ ℚ) (h_step_36782 a₀ : aux_sym_5046 m₀ ℚ) (z₀ : aux_sym_5046 m₀ ℝ) (y₀ : aux_sym_3583 D₀.n ℝ) (t₀ : Fin 2 → aux_sym_5046 D₀.n ℚ)
  (e₀ : Fin 2 → aux_sym_5046 m₀ ℚ)
def aux_sym_10304 (η : ℝ) : Prop := ∀ D ι X t m ρ ψ a z e q, aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → aux_sym_8586 (m := m) ρ ψ a z (aux_sym_816 ι y₀) t e X q →
  aux_sym_6097 ρ ψ a z ι ρ₀ h_step_36782 a₀ z₀ e₀ e X → ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x,
    (∀ i, aux_sym_10278.AuxNs2478 D B (α i) ∧ l i * α i = α i * t i ∧ aux_sym_1065 ρ ψ a (aux_sym_1372 (α i)) (e i) (e' i)) →
      aux_sym_10278.auxDef_11276 D (aux_sym_816 ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
theorem aux_eq_lem_826 : polyDef_3 = ∀ D₀ m₀ ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀, AuxStruct249 (D := D₀) (m := m₀) ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀ → ∃ η > 0, aux_sym_10304 ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀ η := rfl
theorem aux_lt_lem_897 (pos : auxDef_2938) {F : ℕ → ℕ} (aux_sym_8744 : aux_sym_4729.AuxStruct114 F) (eta : aux_sym_4729.AuxNs915.auxDef_8522 F) {R : ℕ} (b : aux_sym_4729.aux_sym_6058 R) (sl : aux_sym_4729.AuxNs915.aux_sym_9112 R D₀) (aux_sym_6506 : m₀ ≤ R)
    (ay : aux_sym_4729.auxDef_6426 ℝ R y₀) (al : aux_sym_4729.auxDef_6426 ℝ R (fun i => aux_sym_1372 (ρ₀ i), aux_sym_1372 h_step_36782, aux_sym_1372 a₀, fun i => aux_sym_1372 (t₀ i), fun i => aux_sym_1372 (e₀ i)))
    (d : AuxStruct249 ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀) : 0 < F R ∧ aux_sym_10304 ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀ (F R : ℝ)⁻¹ := by
  have aux_sym_849 : 0 < F R := ((ack_pos 6 _).trans_eq (Function.iterate_succ_apply' (ack 6) 8 R).symm).trans_le (aux_sym_8744.le R)
  obtain ⟨p, mp, p0, pp, hη⟩ := eta D₀ m₀ ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀ R b sl aux_sym_6506 ay al d
  have aux_sym_5369 : (0 : ℝ) < F R := Nat.cast_pos.2 aux_sym_849
  simp only [← le_inv_mul_iff₀ aux_sym_5369] at hη
  have aux_sym_5940 := inv_pos.2 aux_sym_5369
  refine ⟨aux_sym_849, ?_⟩
  generalize (F R : ℝ)⁻¹ = η at hη aux_sym_5940
  clear eta aux_sym_8744 b sl ay al
  rintro D ι X t m ρ ψ a z e q aux_sym_10091 ex r ⟨κ, aux_sym_3262, -⟩ B T α l e' x hα ⟨-, -, h, aux_sym_442, aux_sym_3546⟩
  have q₀ := d.pair.1
  have q₁ := r.pair.1
  have k₀ := pos _ _ _ _ _ _ _ _ _ d
  have gc := fun {x y} => aux_lem_16028 (κ := κ) (x := x) (y := y) (fun b => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a := a₀) b.2 (by
    rintro _ (rfl | ⟨j, rfl⟩); exacts [rfl, (q₀.lie j j).2.2])).symm) fun b => (aux_sym_3262 b).1
  have on : ∀ x, Commute (aux_sym_1372 a₀) x → ∃ y, (x, y) ∈ AuxStruct114 κ := fun x c => by
    obtain ⟨w, u, rfl⟩ := Algebra.adjoin_le (S := (AuxStruct114 κ).map (AlgHom.fst ℝ _ _)) (by
      rintro _ ⟨b, u, rfl⟩; exact ⟨_, aux_sym_4134 κ ⟨b, Algebra.subset_adjoin u⟩, rfl⟩) (aux_sym_1773 q₀ k₀ d.aux_sym_947 c.symm)
    exact ⟨_, u⟩
  have aux_sym_1860 : ∀ c ∈ Algebra.adjoin ℝ {aux_sym_1372 a₀}, ∃ c' ∈ Algebra.adjoin ℝ {aux_sym_1372 a}, (c, c') ∈ AuxStruct114 κ := fun c u => by
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ _).le u
    exact ⟨_, Algebra.adjoin_le (Set.singleton_subset_iff.2 (AuxNs502.aux_mem_lem_554 ((aux_sym_3262 ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩).2.2.2.2.2 rfl).1))
      (Polynomial.aeval_mem_adjoin_singleton ℝ _), aeval_mem_of_poly_subalgebra_lem (aux_sym_4134 κ ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩) Q⟩
  have ge : ∀ i, (aux_sym_1372 (e₀ i), aux_sym_1372 (e i)) ∈ AuxStruct114 κ := fun i => by
    obtain ⟨w, u⟩ := on _ (aux_sym_10896 q₀ i).symm
    obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨b, v, -⟩ := linear_map_eq_lem_42 u φ
    have : b.1 = e₀ i := v.trans (Matrix.ext fun j k => LinearMap.congr_fun hφ (e₀ i j k))
    exact this ▸ (aux_sym_3262 b).2.2.2.1 i this ▸ aux_sym_4134 κ b
  have h_step_27627 : ∀ u, (aux_sym_248 ρ₀ u, aux_sym_248 ρ (aux_sym_4062 ι *ᵥ u)) ∈ AuxStruct114 κ := fun u => by
    rw [show aux_sym_248 ρ (aux_sym_4062 ι *ᵥ u) = _ from AuxNs502.sum_eq_of_matrix_lem_29 ρ (aux_sym_4062 ι) u, aux_sym_248, prod_mk_sum]
    exact sum_mem fun j _ => (AuxStruct114 κ).smul_mem (x := (_, _)) (by
      have := aux_sym_4134 κ ⟨ρ₀ j, Algebra.subset_adjoin (.inr ⟨j, rfl⟩)⟩
      rwa [(aux_sym_3262 _).2.2.1 j rfl, sum_eq_lem_835] at this) _
  obtain ⟨p', h_step_38612, gp⟩ := aux_sym_1860 p mp
  have h_step_16599 : p' * p' = p' := sub_eq_zero.1 (aux_eq_zero_lem_2094 (by simpa only [Prod.mk_mul_mk, Prod.mk_sub_mk, pp, sub_self] using sub_mem (mul_mem gp gp) gp))
  obtain ⟨ε, Y, pm, aux_sym_1612, hY, P0⟩ : ∃ ε Y, AuxNs51 D ε ∧ Y ∈ Algebra.adjoin ℝ {aux_sym_1372 a} ∧ (∀ u, aux_sym_248 ρ (ε *ᵥ u) = Y * aux_sym_248 ρ u) ∧ p' * Y ≠ 0 := by
    obtain ⟨n, ε, pm, s1, -⟩ := aux_lem_23334 D
    obtain ⟨-, -, -, ht⟩ := AuxNs502.hat (R := ℝ) q₁
    choose Y aux_sym_1612 hY using fun j => ht (ε j) (E.AuxNs2752.aux_sym_3892.2 fun x => ((pm j).1 x).symm)
    by_contra! z
    obtain ⟨B, hB⟩ := AuxNs502.aux_decl_558 q₁ r.pair.2.2 r.aux_sym_947 r.cut.1.1
    obtain rfl : p' = 0 := AuxNs502.aux_sym_8673 hB fun u => by
      rw [← one_mulVec u, ← s1, sum_mulVec, map_sum, Finset.mul_sum, zero_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [hY j u, ← mul_assoc, z _ _ (pm j) (AuxNs502.aux_lem_10580 (aux_sym_1612 j)) (hY j), zero_mul]
    refine p0 (aux_sym_874 fun φ => by_contra fun n => ?_)
    obtain ⟨b, u, v⟩ := linear_map_eq_lem_42 gp φ
    refine r.pair.2.1 ?_
    obtain ⟨b', i⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft ℚ b)).1 (fun _ _ h => Subtype.ext
      ((u ▸ aux_sym_4696 q₀.cm.2.2.2.1 (AuxNs502.mem_of_linear_map_lem φ mp) n).mul_left_cancel (congrArg Subtype.val h))) 1
    rw [← one_mul a, ← map_one κ, ← i, LinearMap.mulLeft_apply, map_mul, v, Matrix.map_zero _ φ.map_zero, zero_mul, zero_mul]
  obtain ⟨s, S⟩ := aux_sym_4787 aux_sym_10091 pm
  have aux_sym_8069 := mul_mem h_step_38612 aux_sym_1612
  let 𝓡 := aux_sym_1905 κ (p' * Y) fun w u => (aux_sym_6257 (gc u).2.symm aux_sym_8069).symm
  have le : ∀ {w}, w ∈ AuxStruct114 κ → w ∈ 𝓡 := fun u => ⟨_, u, rfl⟩
  have r1 : (p, 1) ∈ 𝓡 := ⟨p', gp, by rw [mul_one, mul_assoc, ← aux_sym_6257 (aux_sym_6257 rfl h_step_38612).symm aux_sym_1612, ← mul_assoc, h_step_16599]⟩
  have r2 : ∀ x, (aux_sym_248 ρ₀ (s *ᵥ x), aux_sym_248 ρ x) ∈ 𝓡 := fun x => ⟨_, h_step_27627 _, by
    rw [mul_assoc, mul_assoc, ← hY, ← hY, mulVec_mulVec, mulVec_mulVec, S.aux_sym_6886]⟩
  have all := aux_sym_294 (D := D) (P := fun g => ∃ g₀ ∈ aux_sym_11009 D₀, ∃ A₀ A, Lift ρ₀ h_step_36782 a₀ g₀ A₀ ∧ Lift ρ ψ a g A ∧ s * g = g₀ * s ∧
      g₀ * (1 - s * (ε * aux_sym_4062 ι)) = 1 - s * (ε * aux_sym_4062 ι) ∧ (A₀, A) ∈ 𝓡 ∧ (A₀⁻¹, A⁻¹) ∈ 𝓡)
    ⟨1, aux_mem_lem_1225, 1, 1, aux_lem_411, aux_lem_411, by simp, one_mul _, one_mem _, by rw [inv_one, inv_one]; exact one_mem _⟩
    fun g x ⟨g₀, m₀, A₀, A, u₀, u, a1, a2, a3, aux_sym_6438⟩ => ⟨_, aux_mem_lem_2090 (exp_mem_lem_11 _) m₀, _, _, aux_lem_264 (exp_lem_3 q₀ (s *ᵥ x)) u₀, aux_lem_264 (exp_lem_3 q₁ x) u,
      mul_mem (norm_exp_mem_of_subalgebra_lem (S := aux_sym_8248 s) (aux_eq_lem_7225 pm S x)) (show (g₀, g) ∈ aux_sym_8248 s from a1), by
      have := norm_exp_mem_of_subalgebra_lem (S := aux_sym_8248 (1 - s * (ε * aux_sym_4062 ι))) (x := ad D₀.L ℝ (s *ᵥ x)) (y := 0) (show _ = _ by rw [mul_zero, mul_sub, aux_eq_lem_7183 S, mul_one, sub_self])
      rw [mul_assoc, a2, ← show _ = exp _ * _ from this, exp_zero, mul_one], mul_mem (norm_exp_mem_of_subalgebra_lem (r2 x)) a3, by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.exp_neg, ← Matrix.exp_neg]; exact mul_mem aux_sym_6438 (norm_exp_mem_of_subalgebra_lem (neg_mem (r2 x)))⟩
  obtain ⟨H, uH⟩ := aux_lem_5195 q₁ h aux_sym_442
  have aux_sym_9945 := fun i => aux_mem_lem_2090 (aux_mem_lem_502 aux_sym_442) (hα i).1.2.1
  choose g₀ m₀ A₀ A u₀ u a1 a2 a3 aux_sym_6438 using fun i => all _ (aux_sym_9945 i)
  have rk := hη g₀ A₀ fun i => ⟨m₀ i, u₀ i, fun v => by
    have ce : ∀ {D : AuxStruct54} {ω} {t : aux_sym_5046 D.n ℚ}, aux_sym_9224 D ω → (∀ ω ∈ auxDef_2239 D, ω * t = t * ω) → aux_sym_1372 t * ω = ω * aux_sym_1372 t := fun c k =>
      (Submodule.span_le (p := (Subalgebra.centralizer ℝ {aux_sym_1372 _}).toSubmodule)).2 (by
        rintro _ ⟨ω, u, rfl⟩ _ rfl; exact Commute.map (k ω u).symm aux_sym_8297) (aux_sym_8584 c) _ rfl
    rw [aux_sym_299 S.aux_sym_6886 S.aux_sym_3644 (ce pm.1 (ex i).2) (by
      rw [← Matrix.mul_assoc, ce pm.1 (ex i).2, Matrix.mul_assoc, Matrix.mul_assoc]
      exact congrArg (HMul.hMul ε) ((aux_eq_lem_15563 (t i) ι).symm.trans ((congrArg aux_sym_4062 (ex i).1).trans (aux_eq_lem_15563 ι _)))) (ce S.pm.1 (q₀.inv i).2.2.1) (a1 i) (a2 i)
      (aux_decl_248 (aux_sym_9945 i)).1 (aux_decl_248 (m₀ i)).2]
    refine aux_sym_4092 pm S d.cut.aux_sym_10990.2.2.2 r.cut.2.1 aux_sym_5940.le (fun v => ?_) v
    rw [← aux_eq_lem_12078 aux_sym_442, mulVec_mulVec, mul_sub, mul_assoc h⁻¹, ← show aux_sym_1372 (l i) * aux_sym_1372 (α i) = aux_sym_1372 (α i) * aux_sym_1372 (t i) from
      (map_mul aux_sym_8297 _ _).symm.trans ((congrArg aux_sym_8297 (hα i).2.1).trans (map_mul aux_sym_8297 _ _)), Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv _ (aux_sym_2952 aux_sym_442).1.1]
    simpa only [← mul_assoc, (aux_decl_248 aux_sym_442).1, one_mul, mul_assoc _ (aux_sym_1372 (α i)), (aux_decl_248 (hα i).1.2.1).1, mul_one] using aux_sym_3546 i v⟩
  clear hη aux_sym_3546 all ex aux_sym_10091 aux_sym_3262
  have aux_sym_9789 := fun i => (((show Commute _ _ from (u₀ i).2.1).mul_left (aux_sym_10896 q₀ i)).mul_left (aux_lem_32772 q₀ (m₀ i) (u₀ i)).2.1).symm
  have aux_sym_3392 := fun i => mul_mem (mul_mem (a3 i) (le (ge i))) (aux_sym_6438 i)
  have aux_sym_2954 : ∀ i, A i * aux_sym_1372 (e i) * (A i)⁻¹ * H⁻¹ = H⁻¹ * aux_sym_1372 (e' i) := fun i => by
    obtain ⟨C, aux_sym_3191, c⟩ := (hα i).2.2
    have v := aux_lem_264 (aux_lem_32772 q₁ (aux_sym_9945 i) (u i)) (aux_lem_264 (aux_lem_32772 q₁ aux_sym_442 uH) aux_sym_3191)
    rw [(aux_decl_248 (aux_sym_9945 i)).2] at v
    have := aux_sym_6257 (aux_sym_10896 q₁ i) (aux_mem_lem_1234 r.aux_sym_947 v.2.1 fun x => by rw [v.2.2, one_mulVec])
    refine (IsUnit.of_mul_eq_one _ (aux_lem_29857 q₁ aux_sym_3191).2.1).mul_right_cancel ?_
    simp only [mul_assoc] at this ⊢
    rw [this, c, ← mul_assoc, (aux_lem_29857 q₁ (u i)).2.1, one_mul]
  obtain ⟨y₁, y₂, f, c₁, c₂, c₃, e₁, k⟩ := aux_eq_lem_9857 (Q := aux_sym_1372 h_step_36782 * aux_sym_10634 ρ₀ z₀ y₀) (a := aux_sym_1372 a₀) k₀ (by
      rw [← mul_assoc, aux_eq_lem_3069 q₀, neg_mul, mul_assoc, (aux_lem_6290 q₀ (.refl _) (aux_lem_7826 q₀ y₀).symm).eq, mul_assoc])
    ((aux_sym_4696 q₀.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) d.pair.2).map aux_sym_8297) (aux_sym_9789 1) ((aux_sym_9789 0).mul_right (aux_sym_6257 rfl mp)) (by
      rw [mul_assoc, ← mul_assoc p, ← aux_sym_6257 (aux_sym_9789 0).symm mp, mul_assoc _ p, pp, ← mul_assoc, aux_sym_8941 q₀ (u₀ 0)]) rk
  obtain ⟨w₁, g₁⟩ := on _ c₁
  obtain ⟨w₂, g₂⟩ := on _ c₂
  obtain ⟨f', g₃⟩ := on _ c₃
  have e₂ := aux_lem_26503 (y' := 1) (e₁ ▸ add_mem (add_mem (mul_mem (le g₁) (aux_sym_3392 1)) (mul_mem (le g₂) (sub_mem (one_mem _) (mul_mem (aux_sym_3392 0) r1)))) (le g₃) :
    (1, w₁ * (A 1 * aux_sym_1372 (e 1) * (A 1)⁻¹) + w₂ * (1 - A 0 * aux_sym_1372 (e 0) * (A 0)⁻¹ * 1) + f') ∈ 𝓡) (one_mem 𝓡)
  have h_step_27446 := aux_lem_29857 q₁ uH
  clear aux_sym_3392 aux_sym_9789 rk a1 a2 a3 aux_sym_6438 u₀ m₀ ge h_step_27627 hα on S pos d k₀ e₁ g₁ g₂ c₁ c₂ c₃ hY r1 gp pm aux_sym_9945
  rw [finrank_eq_lem_48 (e' 1) (e' 0)]
  refine Nat.add_le_add_left (aux_sym_138 r aux_sym_8069 P0 (gc g₃).2 uH.2.1 h_step_27446.1 (fun b aux_sym_3044 => ?_) fun v mv => ?_) _
  · let 𝓜 : Submonoid (aux_sym_5046 m ℝ) := ⟨⟨{b | ∃ c ∈ Algebra.adjoin ℝ {aux_sym_1372 a}, ∃ x y, (x, y) ∈ 𝓡 ∧ Commute y (aux_sym_1372 a) ∧ b = c * y},
      fun ⟨c, u, x, y, v, w, e⟩ ⟨c', u', x', y', v', w', e'⟩ => ⟨_, mul_mem u u', _, _, mul_mem v v', w.mul_left w', by
        rw [e, e', mul_assoc, ← mul_assoc y, aux_sym_6257 w u', mul_assoc, mul_assoc]; rfl⟩⟩, 1, one_mem _, 1, 1, one_mem _, .one_left _, (one_mul 1).symm⟩
    have : b ∈ (Algebra.adjoin ℝ _).toSubmodule := aux_sym_1773 q₁ r.pair.2.2 r.aux_sym_947 aux_sym_3044.symm
    rw [Algebra.adjoin_eq_span] at this
    refine (Submodule.span_le (p := ((Algebra.adjoin ℝ {aux_sym_1372 a}).toSubmodule.map (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f')).comap
      (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f' ∘ₗ LinearMap.mulLeft ℝ f'))).2 (fun b u => ?_) this |>.imp fun _ h => ⟨h.1, h.2.symm⟩
    obtain ⟨c, aux_sym_9701, x, y, v, -, rfl⟩ := (Submonoid.closure_le (S := 𝓜)).2 (by
      rintro _ ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
      exacts [⟨_, Algebra.self_mem_adjoin_singleton _ _, 1, 1, one_mem _, .one_left _, (mul_one _).symm⟩,
        ⟨1, one_mem _, _, _, r2 _, aux_lem_7826 q₁ _, ((one_mul _).trans (aux_eq_lem_2489 j)).symm⟩]) u
    obtain ⟨c₀, m₀, e₃⟩ := k x (let ⟨_, w, _⟩ := v; (gc w).1)
    obtain ⟨c', m', w⟩ := aux_sym_1860 c₀ m₀
    have := aux_lem_26503 (y' := c' * f') (e₃ ▸ mul_mem (mul_mem (le g₃) v) (le g₃) : (c₀ * f, f' * y * f') ∈ 𝓡) (mul_mem (le w) (le g₃))
    have aux_sym_6792 := aux_sym_6257 (aux_sym_6257 rfl aux_sym_8069).symm aux_sym_9701
    refine ⟨c * c', Subalgebra.mul_mem _ aux_sym_9701 m', show _ * (c * c' * f') = _ * (f' * (c * y) * f') from ?_⟩
    rw [← mul_assoc f', aux_sym_6257 (gc g₃).2.symm aux_sym_9701, mul_assoc c, mul_assoc c, mul_assoc c, ← mul_assoc _ c, ← mul_assoc _ c, aux_sym_6792, mul_assoc c,
      mul_assoc c, this]
  obtain ⟨v0, v1⟩ := (aux_iff_lem_1028 (aux_injective_lem_332 ((map_mul aux_sym_8297 _ _).trans ((IsUnit.of_mul_eq_one _ h_step_27446.1).mul_left_cancel (by
    rw [← mul_assoc, ← aux_eq_lem_6269, ← aux_sym_2954, mul_assoc, ← aux_sym_2954, ← mul_assoc, aux_sym_8941 q₁ (u 0)]))))).1 mv
  have ev : ∀ i, (A i * aux_sym_1372 (e i) * (A i)⁻¹) *ᵥ H⁻¹ *ᵥ aux_sym_8218 v = H⁻¹ *ᵥ aux_sym_8218 (e' i *ᵥ v) := fun i => by
    rw [mulVec_mulVec, aux_sym_2954, ← mulVec_mulVec, ← eq_of_matrix_lem_481]; rfl
  have := congrArg (· *ᵥ H⁻¹ *ᵥ aux_sym_8218 v) e₂
  simp only [mul_one, ← mulVec_mulVec _ (p' * Y), add_mulVec, ← mulVec_mulVec _ w₁, ← mulVec_mulVec _ w₂, sub_mulVec, one_mulVec, ev, v0, v1,
    sub_self, show aux_sym_8218 (0 : aux_sym_3583 m ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero, zero_add] at this
  exact (mulVec_mulVec _ _ f').symm.trans this

end aux_sym_6671.aux_sym_6529.AuxNs3411
