import Proofs.MvPolynomial.MvpolyComplexAnalytic
import Proofs.MvPolynomial.MvpolyRingHomComplexEq2
import Proofs.MvPolynomial.MvpolyMatrixComplexMem2
import Proofs.MvPolynomial.MvpolyRingHomCoprimeEq
import Proofs.MvPolynomial.MvpolyPolyMatrixLe2
import Proofs.Computability.PrimeComputableFinset2

namespace AuxNs4304

open AuxNs2092.K aux_sym_5167.aux_sym_6953 MvPolynomial AuxNs2315

private theorem aux_ne_zero_lem_136 {g M : ℕ} (h : aux_sym_5756 g ≤ M) : M ≠ 0 :=
  (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) h).ne'

private theorem mvpoly_aeval_eq_of_ring_hom_lem_7 {K L σ ι : Type} [CommRing K] [CommRing L] (i : K →+* L)
    (a : ι → MvPowerSeries σ K) (H : MvPolynomial ι K) :
    aeval (fun c => MvPowerSeries.map i (a c)) (MvPolynomial.map i H) = MvPowerSeries.map i (aeval a H) := by
  induction H using MvPolynomial.induction_on with
  | C x => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p c hp => simp only [map_mul, hp, map_X, aeval_X]

theorem aux_lem_25178 : mvpolyComplexEvalDef_15 := by
  intro g M hL h₄ p
  refine ⟨fun hp => ⟨?_, fun G _ h => h p hp⟩, fun ⟨⟨χ, hχ, h₀⟩, h⟩ => ?_⟩
  · obtain ⟨τ, hτ, c, c₀, rfl⟩ := hp
    obtain ⟨χ, hχ, h₀⟩ := aux_ne_zero_lem_614 aux_lem_27458 aux_lem_12432 (aux_ne_zero_lem_136 hL) h₄ hτ
    refine ⟨χ, hχ, fun b => mul_ne_zero c₀ ?_⟩
    rw [aux_eq_lem_6215 hτ.1]
    exact mul_ne_zero (aux_sym_6445.aux_ne_zero_lem_866 _) (h₀ b)
  · obtain ⟨S, _, X, o, -, -, cone, aux_sym_8220, proper, -⟩ := complex_eq_lem_648 hL h₄
    rw [← cone] at h ⊢
    exact X.aux_sym_10355 aux_sym_8220 (proper χ hχ) h₀ h

theorem aux_lem_25951 : mvpolyComplexCoeffDef_18 := by
  intro g M hL h₄ k G hG
  obtain ⟨S, _, X, o, dom, ne, cone, -, -, value, lin⟩ := complex_eq_lem_648 hL h₄
  rw [← cone]
  refine X.aeval_eval_iff_of_mvpoly_lem_2 ne (o := o) (fun b => ?_)
    (fun s b => (lin s b).imp fun _ => Exists.imp fun _ h ξ _ => h ξ) hG
  simp only [dom, value]
  exact aux_lem_13748 (aux_ne_zero_lem_136 hL) b

theorem aux_lem_12234 : ringHomComplexDef_67 := by
  rintro g M hL h₄ K _ i s ⟨ζ, hζ⟩
  have hM := aux_ne_zero_lem_136 hL
  have := NeZero.mk (pow_ne_zero 2 hM)
  have prim := aux_lem_15304 hM
  obtain ⟨n, -, hn⟩ := (hζ.map_of_injective i.injective).eq_pow_of_pow_eq_one prim.pow_eq_one
  rw [← map_pow] at hn
  obtain ⟨σ, ε, hε, aux_sym_6206, twist⟩ := complex_eq_lem_733 hM h₄ prim
    (((hn ▸ prim).of_map_of_injective i.injective).map_of_injective s.injective)
  have ε₀ : ∀ c, ε c ≠ 0 := fun c e => by simpa [e, hM] using hε c
  refine ⟨σ, ε, hε, fun y hy => ⟨fun c => (ε (σ.symm c))⁻¹ * s (y (σ.symm c)), ?_, fun c => by simp [ε₀]⟩⟩
  obtain ⟨⟨χ, hχ, h₀⟩, -⟩ := (aux_lem_25178 g M hL h₄ _).1 hy
  refine (aux_lem_25178 g M hL h₄ _).2 ⟨⟨σ ∘ χ, aux_sym_6206 χ hχ, fun c => by simpa [ε₀] using h₀ c⟩, fun G hG h => ?_⟩
  have hom : (aeval (fun c => (C (ε (σ.symm c))⁻¹ * X (σ.symm c) : MvPolynomial _ ℂ)) G).IsHomogeneous
      (aux_decl_865 (auxDef_1604 g M)) := by
    simpa using hG.aeval _ fun c => isHomogeneous_C_mul_X (ε (σ.symm c))⁻¹ (σ.symm c)
  have key := eval_eq_zero_of_mvpoly_ring_hom_lem_8 s (a := finsetSumDef_41 M (ζ ^ n)) (y := y)
    (n := auxDef_1604 g M ^ 3 * aux_decl_865 (auxDef_1604 g M)) (fun H hH hd => ?_) hom fun d hd => ?_
  · rw [← key, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply,
      comp_aeval]
    simp
  · have e := (aux_lem_25951 g M hL h₄ _ _ (hH.map i)).2 (fun d h' => by
      rw [← hn, ← funext (eq_of_ring_hom_lem_422 i _), mvpoly_aeval_eq_of_ring_hom_lem_7, MvPowerSeries.coeff_map, hd d h', map_zero]) _ hy
    rw [eval_map, ← eval₂_comp] at e
    exact (map_eq_zero i).1 e
  · rw [← (aux_lem_25951 g M hL h₄ _ _ hG).1 h d hd, ← AlgHom.comp_apply, comp_aeval]
    congr 3
    funext c
    rw [map_mul, aeval_C, aeval_X, eq_of_ring_hom_lem_422, twist, MvPowerSeries.algebraMap_apply, ← mul_assoc, ← map_mul]
    simp [ε₀]

private theorem computable_lem_23 {α : Type} [Primcodable α] {g M : α → ℕ} (hg : Computable g)
    (hM : Computable M) : Computable fun x => auxDef_1604 (g x) (M x) := by
  unfold auxDef_1604
  fun_prop

theorem computable_lem_43 : Computable₂ auxDef_1604 :=
  computable_lem_23 Computable.fst Computable.snd

end AuxNs4304
