import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation92
import Proofs.Padic.PadicMatrixZmodIff
import Proofs.Polynomial.PolyMatrixDetNeZero7
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleEqZero2
import Proofs.IntermediateField.IntermediateFieldPolyMatrix30

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_3159
open Matrix Complex aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.LT.A

theorem aux_sym_2858 (aux_sym_8719 : aux_sym_2639.auxDef_3471) (cm : aux_sym_2902.auxDef_4475) : aux_sym_5162.primeCoprimeDef_6 := fun D p hp y hy t h => by
  obtain ⟨c, hc⟩ := aux_sym_8719 D
  obtain ⟨B, hB⟩ := Finite.exists_le fun i => (t i).natAbs
  obtain ⟨G, q, m, ⟨m0, q0, -⟩, ⟨aux_sym_3336, aux_sym_7167⟩, a⟩ := (hc y hy t B h).1 fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hB i))
  rw [← Polynomial.coeff_zero_eq_eval_zero] at q0
  obtain ⟨z, N, z0, n1, n0, k⟩ := aux_sym_8190 hp (mul_ne_zero (Int.natCast_ne_zero.2 m0.ne') q0) q0 aux_sym_3336 aux_sym_7167
  obtain ⟨a1, a2, a3⟩ := a z z0
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := k _ rfl
  rw [show (ad D.L ℤ t).map Int.cast = ad D.L ℚ (aux_sym_7755 t) from Matrix.ext fun i j => by
    simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, aux_sym_7755]; simp] at aux_sym_9236
  refine ⟨_, N, n1, K.aux_iff_lem_2089.2 ⟨n0, aux_sym_5336, a1.2.2, ⟨aux_sym_10576.aux_decl_130 a1.2.2.1 aux_sym_5336, fun x b => ?_⟩, aux_sym_5555, aux_sym_3657⟩, a2, aux_sym_9236 a3⟩
  obtain ⟨x, b, rfl⟩ := (cm D D _ a1).1.ge b
  show aux_sym_4062 _ *ᵥ _ ∈ _
  rwa [mulVec_mulVec, ← aux_eq_lem_15563, mul_eq_one_comm.1 aux_sym_5336, aux_eq_lem_4667, one_mulVec]

theorem aux_sym_162 {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (c : Lie.aux_sym_7490 A) (s : Aᵀ = A) (h : 2 ≤ r) {μ : Fin r → ℤ} (z : μ ≠ 0) :
    ∃ μ', Lie.aux_sym_5425 A μ μ' ∧ μ' ≠ μ ∧ μ' ≠ -μ := by
  by_contra! k
  have w : ∀ i, μ i ≠ 0 → A *ᵥ Pi.single i (μ i) = μ + μ := fun i a => by
    have := k _ ⟨_, .s 0 i .z, rfl⟩ fun e => a (by simpa [c.two] using congrFun e i)
    rw [zero_vecMul, sub_zero, zero_add, sub_eq_iff_eq_add, eq_comm, neg_add_eq_iff_eq_add] at this
    exact this
  obtain ⟨i, a⟩ := Function.ne_iff.1 z
  obtain ⟨d, -, p⟩ := c.pos
  have := Fin.nontrivial_iff_two_le.2 h
  refine Set.singleton_ne_univ i (c.con {i} ⟨i, rfl⟩ ?_)
  rintro _ rfl j b
  have e : μ j ≠ 0 := fun e => b (by simpa [e, show μ _ ≠ 0 from a, show A j _ = A _ j from (congrFun₂ s j _).symm] using congrFun (w _ a) j)
  by_contra n
  have := eq_zero_of_mulVec_eq_zero (left_ne_zero_of_mul (det_mul A _ ▸ p.det_pos.ne')) ((mulVec_sub _ _ _).trans
    (sub_eq_zero.2 ((w j e).trans (w _ a).symm)))
  exact e (by simpa [Pi.single_eq_of_ne (show j ≠ _ from n)] using congrFun this j)

theorem aux_sym_2442 (aux_sym_4565 : aux_sym_10278.auxDef_5371) : aux_sym_5162.auxDef_3520 := by
  rintro D ⟨E, ⟨m, r, A, U, P, cm, ⟨s1, s2⟩, ty⟩, al⟩ ⟨n0, aux_sym_2891⟩
  have : Nonempty (Fin D.n) := ⟨⟨0, n0⟩⟩
  obtain ⟨j, u⟩ := not_forall.1 (mt iSup_eq_bot.2 (s1.trans_ne top_ne_bot))
  have hU : U j = ⊤ := (aux_sym_2891 _ fun x y b => (show ⊤ ≤ (U j).comap (-(ad D.L ℚ y).mulVecLin) from s1.ge.trans (iSup_le fun i x a => by
    show -(ad D.L ℚ y *ᵥ x) ∈ U j
    by_cases e : i = j
    · subst e
      obtain ⟨φ, f⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := aux_sym_4674.1 ((P i).gen.1.1 _ (Submodule.subset_span ⟨y, b, rfl⟩) _ (Submodule.subset_span ⟨x, a, rfl⟩)) φ
      exact neg_mem (Eq.mp (congrArg (· ∈ U i) ((congrArg (φ ∘ ·) (complex_eq_lem_688 y x).symm).trans (funext fun k => LinearMap.congr_fun f _))) this)
    · rw [aux_iff_lem_1823.1 (s2 i j e a) y b, neg_zero]; exact zero_mem _)) trivial |> Eq.mpr (congrArg (· ∈ U j) (aux_eq_lem_10312 x y))).resolve_left u
  replace al := al j
  obtain ⟨F, aux_sym_4960, r2, σ, z⟩ := ty j
  dsimp only at al
  generalize P j = P at al F z
  generalize U j = U at hU P al F z
  subst hU
  have t := aux_sym_9805 P
  refine aux_sym_4565 D ⟨fun e => z (funext fun i => aux_eq_lem_5759 ((aux_sym_4448 P σ i).symm.trans ?_) (aux_ne_zero_lem_852 (t.e0 i))), aux_sym_2891⟩ (by_contra fun b => ?_)
    ⟨_, mem_connectedComponentIn D.mem, E, _, _, P, cm, F, aux_sym_4960, r2⟩
  · rw [show aux_sym_135 D.y₀ = 0 from funext fun k => by simp [aux_sym_135, e]]; simp
  obtain ⟨μ', w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_162 P.aux_sym_1814.1 aux_sym_4960 r2 z
  obtain ⟨ρ, rfl⟩ := al σ _ w
  have aux_sym_10535 : ¬ aux_sym_360 E σ ρ := fun h => (h.aux_sym_105 cm).elim (fun h => aux_sym_3055 (aux_lem_13469 P h)) fun h => aux_sym_2416 (aux_eq_lem_13864 P h)
  obtain ⟨π, p1, p2, aux_sym_838, aux_sym_2364, -⟩ := aux_sym_3763 D.mem P t cm
  have k : ∀ φ : ℂ →ₗ[ℚ] ℚ, ∃ q : ℚ, (LinearMap.toMatrix' π).map φ = q • 1 := fun φ => by_contra fun h => b ⟨_, fun z => by
    have : LinearMap.toMatrix' π * ad D.L ℂ (aux_sym_5937 _ z) = ad D.L ℂ (aux_sym_5937 _ z) * LinearMap.toMatrix' π := ext_iff_mulVec.2 fun v => by
      simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact (aux_sym_2364 _ v).trans (aux_sym_838 _ v)
    ext i j
    simpa [aux_sym_10566, mul_apply, mul_comm (π _ _), ← Rat.smul_def, mul_comm (φ _)] using congrArg φ (congrFun₂ this i j), not_exists.1 h⟩
  obtain ⟨o⟩ := this
  have e : LinearMap.toMatrix' π = LinearMap.toMatrix' π o o • 1 := Matrix.ext fun a a' => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      obtain ⟨q, h⟩ := k φ
      have h : ∀ a a', φ (LinearMap.toMatrix' π a a') = (q • (1 : aux_sym_5046 D.n ℚ)) a a' := congrFun₂ h
      generalize LinearMap.toMatrix' π = M at h
      by_cases e : a = a' <;> simp [e, h])
  generalize LinearMap.toMatrix' π o o = s at e
  have e' : ∀ x, π x = s • x := fun x => by rw [← LinearMap.toMatrix'_mulVec, e, smul_mulVec, one_mulVec]
  let i : Fin (r j) := ⟨0, P.aux_sym_1814.2⟩
  obtain rfl : s = 1 := smul_left_injective ℂ (t.e0 i) ((e' _).symm.trans ((p2 _ (aux_mem_lem_1976 i)).trans (one_smul _ _).symm))
  have a : ∀ x, x ∈ aux_sym_5737 D.L P.e P.f := fun x => by simpa [e'] using p1 x
  exact t.aux_sym_284 i (by simpa only [aux_eq_lem_4214] using t.aux_sym_1126 F aux_sym_10535 (a (S σ.symm (P.e i))) (a (S ρ.symm (P.f i))))

end aux_sym_6671.aux_sym_4504.aux_sym_3159
