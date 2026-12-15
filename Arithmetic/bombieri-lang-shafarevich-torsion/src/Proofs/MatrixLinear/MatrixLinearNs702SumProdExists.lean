import Proofs.PolynomialRings.UniformBoundsCombinatoricsGraphNs888
import Proofs.MatrixLinear.MatrixLinearNs718MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs702
open Submodule
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs240 CoreArithmeticNs228 matrix_linear_eq_lem_536 coreArithmeticDef_1216)
open MatrixLinearNs2160.MatrixLinearNs718.ArtinGaloisNs1342 (prod_le_lem prod_mem_lem_250 artin_galois_eq_lem_8960)
section
variable {Ω R L σ τ I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] [Fintype I] [DecidableEq I] {p : ℕ} {t : σ → Ω} {C₀ : Ω →+ Ω} {C : L →+ L}
theorem sum_prod_exists_lem (h₀ : MatrixLinearNs240 p t C₀) {y : τ → R} {C' : R →+ R} {ι : I → R →ₐ[Ω] L} (hR : MatrixLinearNs240 p (Sum.elim (algebraMap Ω R ∘ t) y) C')
    (hL : MatrixLinearNs240 p (Sum.elim (algebraMap Ω L ∘ t) fun i : I × τ => ι i.1 (y i.2)) C) :
    ∃ (w : Ω → (I → σ ⊕ τ → Fin p) → Ω) (u : (σ ⊕ τ → Fin p) → Ω), ∀ c (g : I → R),
      C (c • ∏ i, ι i (g i)) = ∑ Γ, w c Γ • ∏ i, ι i (C' (u (Γ i) • g i)) := by
  refine ⟨fun c Γ => if ∀ i : I × τ, (Γ i.1 (.inr i.2)).1 + 1 = p then C₀ (c * ∏ i, ∏ l, t l ^ (Γ i (.inl l)).1) else 0,
    fun γ => ∏ l, t l ^ (γ (.inl l)).rev.1, fun c g => ?_⟩
  choose h e using fun i => hR.gen (g i)
  have : ∏ i, ι i (g i) = ∑ Γ : I → σ ⊕ τ → Fin p, (∏ i, ι i (h i (Γ i))) ^ p * ((∏ i, ∏ l, t l ^ (Γ i (.inl l)).1) •
      ∏ i : I × τ, ι i.1 (y i.2) ^ (Γ i.1 (.inr i.2)).1) := by
    simp only [e, map_sum, Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun Γ _ => ?_
    simp [Fintype.prod_sum_type, Fintype.prod_prod_type, Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_pow]
  rw [this, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  rw [← mul_smul_comm, smul_smul, hL.lin, coreArithmeticDef_1216 h₀ hL _ fun i => Γ i.1 (.inr i.2)]
  beta_reduce
  split_ifs with q
  · rw [mul_comm, Algebra.smul_def]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => congrArg _ ?_)
    have : ∀ l, (Γ i (.inr l)).rev.1 = 0 := fun l => by have := q (i, l); simp only [Fin.val_rev] at *; omega
    rw [← hR.mvpoly_poly_tot_deg_exists_lem (h i) (Γ i), ← e i, Algebra.smul_def]
    simp [Fintype.prod_sum_type, this, -Fin.val_rev]
  · simp
end
theorem card_prod_mem_of_submodule_lem {k L ι : Type} [Field k] [Field L] [Algebra k L] [Fintype ι] {T : Submodule k L} (o : 1 ∈ T) {t : ι → L} (h : ∀ i, t i ∈ T)
    {p : ℕ} (γ : ι → Fin p) : ∏ i, t i ^ (γ i).1 ∈ T ^ (Fintype.card ι * (p - 1)) := by
  rw [pow_mul', ← Finset.card_univ, ← Finset.prod_const]
  refine prod_mem_lem_250 fun i => ?_
  have := mul_mem_mul (pow_mem_pow T (h i) (γ i).1) (pow_mem_pow T o (p - 1 - (γ i).1))
  rwa [one_pow, mul_one, ← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (γ i).2)] at this
theorem matrix_linear_eq_lem_10280 : UniformBounds.IsSubmoduleCardProdMemPred := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ f hR Θ F r1 L I _ _ _ _ _ _ ι C' IsConvexMeasureExistsPred82
  have hC : MatrixLinearNs240 p (Sum.elim (algebraMap Ω L ∘ t) fun i : I × κ => ι i.1 (y i.2)) C' := IsConvexMeasureExistsPred82
  obtain ⟨C₀, h₀⟩ := matrix_linear_eq_lem_536 p k Ω _ _ _ hp f₀
  obtain ⟨w, u, st⟩ := sum_prod_exists_lem h₀ hR hC
  have one : ∏ i, Θ.map (ι i).toLinearMap ≤ CoreArithmeticNs228 C' (∏ i, F.map (ι i).toLinearMap) := prod_le_lem fun g hg c => by
    choose g' m' e' using hg
    obtain rfl := funext e'
    change C' (c • ∏ i, ι i (g' i)) ∈ _
    rw [st]
    exact sum_mem fun Γ _ => smul_mem _ _ (prod_mem_lem_250 fun i => mem_map_of_mem (r1 _ (smul_mem _ _ (m' i))))
  have one' : ∀ x ∈ ∏ i, Θ.map (ι i).toLinearMap, C' x ∈ ∏ i, F.map (ι i).toLinearMap := fun x hx => by
    have : C' ((1 : Ω) • x) ∈ _ := one hx 1
    rwa [one_smul] at this
  refine ⟨one', fun G r2 coreArithmeticDef_1832 => ?_⟩
  obtain ⟨T, eT⟩ : ∃ T, T = span k (insert 1 (Set.range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  rw [← eT]
  have artin_galois_le_lem_508 : MatrixLinearNs2160.MatrixLinearNs718.ArtinGaloisNs1342.coreArithmeticDef_62 Ω G = ∏ i, Θ.map (ι i).toLinearMap := coreArithmeticDef_1832
  have h_step_hyp_38604 : MatrixLinearNs2160.MatrixLinearNs718.ArtinGaloisNs1342.coreArithmeticDef_62 Ω T = 1 := by
    rw [eT, artin_galois_eq_lem_8960]
    refine le_antisymm (span_le.2 ?_) (one_le.2 (subset_span (.inl rfl)))
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [one_le.1 le_rfl, mem_one.2 ⟨_, rfl⟩]
  refine le_antisymm (span_le.2 ?_) (prod_le_lem fun g hg => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have : x ∈ MatrixLinearNs2160.MatrixLinearNs718.ArtinGaloisNs1342.coreArithmeticDef_62 Ω (T ^ (Fintype.card τ * (p - 1)) * G) := subset_span hx
    rw [map_mul, map_pow, h_step_hyp_38604, one_pow, one_mul, artin_galois_le_lem_508] at this
    exact one' x this
  choose h log_height_discr_finrank_exists_lem artin_galois_eq_lem_8148 using hg
  obtain rfl := funext artin_galois_eq_lem_8148
  choose g coreArithmeticDef_2634 eg using fun i => r2 _ (log_height_discr_finrank_exists_lem i)
  have lo : MatrixLinearNs2160.MatrixLinearNs718.ArtinGaloisNs1342.coreArithmeticDef_62 Ω G ≤ CoreArithmeticNs228 C' (span Ω (C' '' (T ^ (Fintype.card τ * (p - 1)) * G :))) := span_le.2 fun x hx c => by
    obtain ⟨v, rfl⟩ := h₀.gen c
    simp only [Algebra.smul_def, map_sum, Finset.sum_mul, map_mul, map_pow, map_prod, mul_assoc, hC.lin]
    refine sum_mem fun γ _ => Algebra.smul_def (v γ) (C' _) ▸ smul_mem _ _ (subset_span ⟨_, mul_mem_mul ?_ hx, rfl⟩)
    exact card_prod_mem_of_submodule_lem (T := T) (t := fun i => algebraMap Ω L (t i)) (eT ▸ subset_span (.inl rfl)) (fun i => eT ▸ subset_span (.inr ⟨i, rfl⟩)) γ
  have p0 := hp.pos
  have linear_recurrence_eq_lem_486 := lo (artin_galois_le_lem_508 ▸ prod_mem_lem_250 fun i => mem_map_of_mem (coreArithmeticDef_2634 i)) (∏ i, t i ^ (p - 1))
  have linear_recurrence_eq_lem_500 := st (∏ i, t i ^ (p - 1)) fun i => h i ^ p * ∏ l, y l ^ (p - 1)
  have linear_recurrence_eq_lem_320 := coreArithmeticDef_1216 h₀ hC (∏ i, t i ^ (p - 1)) fun _ => ⟨p - 1, by omega⟩
  rw [if_pos fun _ => Nat.sub_add_cancel p0, (h₀.mon fun _ => ⟨p - 1, by omega⟩).trans (if_pos fun _ => Nat.sub_add_cancel p0), map_one,
    Fintype.prod_prod_type] at linear_recurrence_eq_lem_320
  simp only [← mul_smul_comm, hR.lin, mul_comm (h _), ← eg, ← st] at linear_recurrence_eq_lem_500
  simp only [map_mul, map_pow, map_prod, Finset.prod_mul_distrib] at linear_recurrence_eq_lem_500
  rw [Finset.prod_pow _ p, ← mul_smul_comm, hC.lin, linear_recurrence_eq_lem_320, mul_one] at linear_recurrence_eq_lem_500
  exact linear_recurrence_eq_lem_500 ▸ linear_recurrence_eq_lem_486
end UniformBounds.MatrixLinearNs702
