import Proofs.Matrix.MatrixLinearMapComplex22
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero9
import Proofs.Matrix.MatrixRingHomSubgroup3
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.General.AuxLeLemmas198

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxNs2056
open Matrix Complex aux_sym_2281.B aux_sym_6671.AuxStruct23 Filter Topology Metric
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_6119 aux_sym_5458 aux_sym_2941 aux_sym_5808 aux_sym_822 aux_sym_345 toR toC aux_sym_1179 den matrixComplexDerivDef_4 aux_sym_9136 aux_sym_5344 aux_sym_472 aux_sym_5591)
open aux_sym_9078.aux_sym_918 (aux_sym_3555 aux_sym_4059 aux_sym_7137 aux_eq_lem_14113)
open aux_sym_6671.aux_sym_10665 (aux_sym_364)
variable {g : ℕ}
section
variable {D : AuxStruct54} {b : Fin D.n → AuxNs196 g ℤ} {π : aux_sym_3628 g → aux_sym_3583 D.n ℝ} (h : aux_sym_6412 D b π)
include h
theorem aux_sym_6412.matrix_det_le_lem_17 : ∃ (F : aux_sym_3628 g → aux_sym_2504 D.L D.y₀) (p q : ℕ), 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧ (∀ i j, ∃ (φ : AuxNs196 g ℂ →ₗ[ℂ] ℂ) (s : aux_sym_3628 g), ∀ τ,
    F τ i j = φ (aux_sym_7538 τ s)) ∧ ∀ τ ∈ aux_sym_5808 g, AuxNs564 D.L D.y₀ (π τ) (F τ) ∧ ∀ (β : aux_sym_5458 g) (γ : aux_sym_5527 D.n), aux_sym_6157 b β.1 γ.1 →
      ∃ u : Matrix _ _ ℂ, aux_sym_364 D γ * of (F τ) = of (F (aux_sym_9078.aux_sym_47 β.1 τ)) * u ∧ u.det ^ p = (den β.1 τ).det ^ q := by
  obtain ⟨S, s, aux_sym_8429⟩ := h.sym
  let B := Module.finBasisOfFinrankEq ℂ S aux_sym_8429
  obtain ⟨l, hl⟩ := (aux_sym_74 ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.aux_sym_9417)
  let cg : aux_sym_3628 g →* Module.End ℂ S := ⟨⟨fun a => (LinearMap.mulLeftRight ℂ (a, aᵀ)).restrict fun x u => (s _).2 (by
      rw [LinearMap.mulLeftRight_apply, IsSymm, transpose_mul, transpose_mul, transpose_transpose, ((s x).1 u).eq, mul_assoc]),
    LinearMap.ext fun x => Subtype.ext (show 1 * x.1 * 1ᵀ = x.1 by rw [transpose_one, one_mul, mul_one])⟩,
    fun a a' => LinearMap.ext fun x => Subtype.ext (show a * a' * x.1 * (a * a')ᵀ = a * (a' * x.1 * a'ᵀ) * aᵀ by
      simp only [transpose_mul, mul_assoc])⟩
  obtain ⟨p, q, p0, q0, aux_sym_9366⟩ : ∃ p q : ℕ, 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧
      ∀ a : aux_sym_3628 g, a.det ≠ 0 → LinearMap.det (cg a) ^ p = a.det ^ q := by
    cases g with
    | zero => exact ⟨1, 1, one_pos, ⟨one_pos, le_rfl⟩, fun a _ => by rw [Subsingleton.elim a 1, map_one, map_one, det_one]⟩
    | succ m =>
      have : Nontrivial S := ⟨⟨1, (s _).2 isSymm_one⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩
      have rk : Module.finrank ℂ S ≤ (m + 1) * (m + 1) := S.finrank_le.trans_eq (by rw [Module.finrank_matrix]; simp)
      refine ⟨m + 1, 2 * Module.finrank ℂ S, m.succ_pos, ⟨mul_pos two_pos Module.finrank_pos, by omega⟩,
        det_eq_of_complex_lem_5 (LinearMap.det.comp cg) fun c => ?_⟩
      rw [MonoidHom.comp_apply, show cg (c • 1) = c ^ 2 • 1 from LinearMap.ext fun x => Subtype.ext
        (show c • 1 * x.1 * (c • 1)ᵀ = c ^ 2 • x.1 by
          rw [transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two]),
        LinearMap.det_smul, map_one, mul_one, pow_mul]
  have k : ∀ τ x, aux_sym_74 ℂ b ((of fun i j => l (aux_sym_7538 τ (B j)) i) *ᵥ x) = aux_sym_7538 τ (B.equivFun.symm x) := fun τ x => by
    obtain ⟨z, e⟩ := h.aux_eq_lem_4432 (aux_lem_26454 τ ((s _).1 (B.equivFun.symm x).2))
    rw [← e, ← show l (aux_sym_74 ℂ b z) = z from LinearMap.congr_fun hl z, e, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum,
      map_sum]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct, Finset.sum_apply, mul_comm])
  have aux_sym_4537 : ∀ {A A' : Matrix (Fin D.n) (Fin (aux_sym_3558 D.L D.y₀)) ℂ}, (∀ x, aux_sym_74 ℂ b (A *ᵥ x) = aux_sym_74 ℂ b (A' *ᵥ x)) → A = A' := fun e =>
    Matrix.ext fun i j => by simpa using congrFun (h.aux_sym_9417 (e (Pi.single j 1))) i
  refine ⟨fun τ i j => l (aux_sym_7538 τ (B j)) i, p, q, p0, q0, fun i j => ⟨LinearMap.proj i ∘ₗ l, B j, fun _ => rfl⟩, fun τ t =>
    ⟨⟨h.bij.1 t, aux_sym_4537 fun x => smul_right_injective _ (two_ne_zero (α := ℂ)) ?_, ?_⟩, fun β γ a =>
      ⟨LinearMap.toMatrix B B (cg (den β.1 τ)), aux_sym_4537 fun x => aux_decl_336 (w := β.1.map (Int.castRingHom ℂ)) (w' := β⁻¹.1.map (Int.castRingHom ℂ))
        (by rw [← Matrix.map_mul, aux_sym_9078.aux_sym_918.aux_eq_lem_14113]; exact map_one (Int.castRingHom ℂ).mapMatrix) ?_,
        by rw [LinearMap.det_toMatrix, aux_sym_9366 _ (((aux_sym_9078.aux_lem_15994 g).2.1 β).2 τ t).1]⟩⟩⟩
  · have e : toC (aux_sym_9078.aux_sym_822 τ) = (2 : ℂ) • aux_sym_74 ℂ b fun i => π τ i := by
      rw [h.aux_sym_822 τ t, ← map_smul, ← map_smul]
      exact (eq_of_ring_hom_lem_126 ofRealHom _).trans (congrArg _ (funext fun i => by simp))
    change (2 : ℂ) • _ = (2 : ℂ) • _
    rw [← mulVec_mulVec, aux_sym_2281.AuxNs2912.complex_eq_lem_93, h.aux_sym_1028, smul_mulVec, map_smul, k, ← complex_eq_lem_365 t, e, smul_sub, smul_mul_assoc, mul_smul_comm]
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x e => ?_)).trans (Module.finrank_fin_fun ℂ)
    exact B.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (aux_lem_11062 τ _ ((k τ x).symm.trans ((congrArg _ e).trans (map_zero _)))))
  · obtain ⟨z, rfl⟩ := B.equivFun.surjective x
    refine Eq.trans ?_ (congrArg (fun y => aux_sym_74 ℂ b y * _) (mulVec_mulVec _ _ _))
    rw [← mulVec_mulVec, k, show LinearMap.toMatrix B B (cg (den β.1 τ)) *ᵥ B.equivFun z =
      B.equivFun (cg (den β.1 τ) z) from LinearMap.toMatrix_mulVec_repr B B _ z, LinearEquiv.symm_apply_apply]
    refine (a.map (Int.castRingHom ℂ) _).symm.trans ?_
    rw [k, LinearEquiv.symm_apply_apply, complex_lem_360 β t]
    rfl
variable {t : aux_sym_3583 D.n ℝ → aux_sym_3628 g} (ht : ∀ τ ∈ aux_sym_5808 g, t (π τ) = τ)
include ht
theorem aux_sym_6412.aux_lem_3247 (fr : auxDef_9268) (aux_sym_4243 : aux_sym_2281.auxDef_12162) : (∀ y, D.AuxNs4853 y → HasDerivAt (fun s i j => t (y s) i j) 0 0 →
    ∀ i, deriv (fun s => D.co D.y₀ (y s) i) 0 = 0) ∧ ∃ H ∈ AuxStruct23.aux_sym_5355 D, ∃ p q : ℕ, 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧
      ∀ τ ∈ aux_sym_5808 g, H (π τ) ≠ 0 ∧
      ∀ (β : aux_sym_5458 g) (γ : aux_sym_5527 D.n), aux_sym_6157 b β.1 γ.1 →
        H (π (aux_sym_9078.aux_sym_47 β.1 τ)) ^ p * (den β.1 τ).det ^ q = D.aux_sym_9256 (aux_sym_364 D γ) (π τ) ^ p * H (π τ) ^ p := by
  obtain ⟨F, p, q, p0, q0, f1, f2⟩ := h.matrix_det_le_lem_17
  obtain ⟨B, T, d, _, -, aux_sym_5420, ⟨E, e⟩, k⟩ := fr D
  choose φ s f1 using f1
  have k' := fun τ m => (k _ (h.bij.1 m)).2.2.2.2.2 _ (f2 τ m).1
  have d0 : ∀ τ ∈ aux_sym_5808 g, d (F τ) ≠ 0 := fun τ m => let ⟨_, a, _, c⟩ := (k' τ m).2; c.trans_ne a
  refine ⟨fun y a z i => ?_, fun y => d (F (t y)), ?_, p, q, p0, q0, fun τ m => ⟨(congrArg (fun x => d (F x)) (ht τ m)).trans_ne (d0 τ m), fun β γ a => ?_⟩⟩
  · have m : ∀ r ∈ ball (0 : ℂ) 1, t (y r) ∈ aux_sym_5808 g ∧ D.co D.y₀ (y r) = T (F (t (y r))) := fun r u => by
      obtain ⟨τ, m, c⟩ := h.bij.2.2 (a.2.1 r u)
      rw [← c, ht τ m]
      exact ⟨m, (k' τ m).1.symm⟩
    have aux_sym_5884 : Differentiable ℂ fun x : Fin g → Fin g → ℂ => F (of x) := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
      simp only [f1]
      exact mem_of_linear_map_subring_lem_3 (R := aux_sym_3635 _) (t := of) differentiable_const (fun i j => show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x i j by
        fun_prop) _ _
    have aux_sym_3391 : DifferentiableAt ℂ (T ∘ fun x : Fin g → Fin g → ℂ => F (of x)) fun i j => t (y 0) i j :=
      .comp _ ((aux_sym_5420 _).2 (d0 _ (m 0 (mem_ball_self one_pos)).1)).differentiableAt (aux_sym_5884 _)
    have d2 := aux_sym_3391.hasFDerivAt.comp_hasDerivAt 0 z
    have := d2.congr_of_eventuallyEq (f₁ := fun r => D.co D.y₀ (y r))
      (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (m r u).2)
    rw [map_zero] at this
    exact (hasDerivAt_pi.1 this i).deriv
  · simp only [e, det_apply', Matrix.mul_apply, of_apply, f1]
    exact aux_sym_5526 fun _ _ => mul_mem (mem_of_complex_lem_118 _) (prod_lem_85 fun _ _ => aux_sym_5526 fun _ _ => mul_mem (mem_of_complex_lem_118 _) (mem_of_linear_map_subring_lem_3 mem_of_complex_lem_118 (h.aux_sym_6188 ht fr aux_sym_4243) _ _))
  · obtain ⟨u, u1, aux_sym_8753⟩ := (f2 τ m).2 β γ a
    obtain ⟨w, -, aux_sym_3055, aux_sym_2416⟩ := (k' τ m).2
    beta_reduce
    rw [ht τ m, ht _ (aux_sym_9078.aux_sym_918.aux_sym_9938 aux_sym_9078.aux_lem_15994 β m), ← aux_sym_8753, ← mul_pow, ← mul_pow, aux_sym_2416, ← (k _ (h.bij.1 m)).2.2.2.2.1, e,
      show d (aux_sym_364 D γ * aux_sym_304 D B (π τ) :) = (E * (aux_sym_364 D γ * aux_sym_304 D B (π τ))).det from e _, ← det_mul, ← det_mul]
    exact congrArg (fun M => det M ^ p) ((Matrix.mul_assoc _ _ _).trans ((congrArg (E * ·) (u1.symm.trans
      (by rw [aux_sym_3055]; exact (Matrix.mul_assoc _ _ _).symm : _ = aux_sym_364 D γ * aux_sym_304 D B (π τ) * w))).trans (Matrix.mul_assoc _ _ _).symm))
end
theorem aux_sym_204 {L : ℕ} (h_step_43083 : 0 < L) {H : Subgroup (aux_sym_5458 g)} (h : ∀ δ : aux_sym_5458 g, aux_sym_9078.AuxNs1940 L δ.1 1 → δ ∈ H) : H.index ≤ (L ^ (g + g)) ^ (g + g) := by
  have : NeZero L := ⟨h_step_43083.ne'⟩
  refine (Nat.card_le_card_of_injective (β := aux_sym_6975 g → aux_sym_6975 g → ZMod L) (fun q : aux_sym_5458 g ⧸ H => aux_sym_3555 L q.out.1) fun a b e => ?_).trans_eq (by simp)
  refine (QuotientGroup.out_eq' a).symm.trans ((QuotientGroup.eq.2 (h _ (aux_sym_4059.2 ?_))).trans (QuotientGroup.out_eq' b))
  rw [Submonoid.coe_mul, map_mul, ← show aux_sym_3555 L a.out.1 = aux_sym_3555 L b.out.1 from e, ← map_mul, ← Submonoid.coe_mul, inv_mul_cancel]
  rfl
open aux_sym_4729 aux_sym_4729.AuxNs4961 in
theorem aux_sym_9104 (a2 : aux_sym_9078.aux_sym_10) (lc : aux_sym_9078.aux_sym_672) (aux_sym_4350 : aux_sym_9078.aux_sym_5475.aux_sym_2033) (aux_sym_9701 : aux_sym_9078.aux_sym_5475.complexDef_634) (aux_sym_4243 : aux_sym_2281.auxDef_12162) (fr : auxDef_9268) (lv : aux_sym_6671.F.aux_sym_3085) : AuxNs5875.H.complexProdDef_14 := by
  intro g D ρ π s N 𝒯 R aux_sym_9989 aux_sym_9946 aux_sym_3389 aux_sym_533 aux_sym_1491 _
  classical
  obtain ⟨b, rfl, h⟩ := eq_of_linear_map_lem_29 s
  have l1 := aux_sym_9078.aux_lem_18853
  have aux_sym_1247 := aux_sym_9078.aux_lem_15994
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 aux_sym_9989
  have aux_sym_1252 : R * (R * R) ≤ A 1 R := (pow_three R).ge.trans (aux_sym_9569 aux_sym_3389 (j := 0) le_rfl (aux_sym_2745 aux_sym_3389 (by decide)))
  have r2 : g + g ≤ AuxNs924.aux_sym_9569 R := by nlinarith [AuxNs924.aux_le_lem_4 R]
  have aux_sym_6612 : 65536 ≤ R := aux_sym_3389
  have aux_sym_6544 : N ^ 2 ≤ R * R := (pow_two N).trans_le (Nat.mul_le_mul aux_sym_1491 aux_sym_1491)
  obtain ⟨aux_sym_9404, aux_sym_9858⟩ := aux_sym_10278.T.aux_lem_19164 g N 𝒯 aux_sym_9989
  obtain ⟨e, e0, aux_sym_8738, aux_sym_9404⟩ : ∃ e, 0 < e ∧ e ≤ A 2 R ∧ ∀ (δ : aux_sym_5458 g) (z : ℂ), ∀ τ ∈ aux_sym_5808 g, δ ∈ aux_sym_472 g N →
      aux_sym_9136 N (aux_sym_9078.aux_sym_47 δ.1 τ) = z • aux_sym_9136 N τ → z ^ (2 * e) = (den δ.1 τ).det ^ e :=
    ⟨_, mul_pos (mul_pos (by decide) (pow_pos aux_sym_9989.1 2)) (Nat.factorial_pos _), aux_sym_255 aux_sym_3389 ((Nat.mul_le_mul (by omega) aux_sym_6544).trans aux_sym_1252)
      ((AuxNs924.aux_lem_14268 _).trans ((AuxNs924.aux_sym_4375 (le_trans (by simp) (AuxNs924.aux_sym_32 (a := N) (b := g + g) (by have := AuxNs924.aux_le_lem_10351 R; omega)
        (by omega)))).trans (AuxNs924.aux_le_lem_5047 (k := 3) aux_sym_3389))), aux_sym_9404⟩
  have aux_sym_9982 := (aux_sym_204 (mul_pos two_pos (pow_pos aux_sym_9989.1 2)) aux_sym_9858).trans (aux_sym_9569 aux_sym_3389 (aux_sym_9569 aux_sym_3389 ((Nat.mul_le_mul (by omega) aux_sym_6544).trans aux_sym_1252)
    (r2.trans (AuxNs924.aux_le_lem_5047 (k := 1) aux_sym_3389))) (up (r2.trans (AuxNs924.aux_le_lem_5047 (k := 1) aux_sym_3389))))
  replace lc := lc g N 𝒯 aux_sym_9989
  obtain ⟨aux_sym_3759, -, _, c', _, -, -, -, -, -, B⟩ := aux_sym_9989
  obtain ⟨t, ht⟩ : ∃ t : aux_sym_3583 D.n ℝ → aux_sym_3628 g, ∀ τ ∈ aux_sym_5808 g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : aux_sym_3583 D.n ℝ → Prop}, (∀ τ ∈ aux_sym_5808 g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, ⟨q0, aux_sym_9366⟩, h2⟩ := h.aux_lem_3247 ht fr aux_sym_4243
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : aux_sym_5458 g →* aux_sym_5527 D.n, (∀ β, auxDef_4889 D.L D.y₀ (Φ β)) ∧ ∀ β, aux_sym_6157 b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.aux_sym_5902 aux_sym_1247
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).aux_lem_361 h.inj (aux_eq_lem_14113 _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (aux_sym_472 g N).map Φ ≤ D.aux_sym_5807 N := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D N).1 _).2 ⟨f1 β, aux_iff_lem_342.2 (((f2 β).aux_sym_27 N).aux_lem_361 (w' := aux_sym_3555 N β⁻¹.1) (h.aux_sym_3339 aux_sym_3759)
      (by rw [← map_mul, aux_eq_lem_14113, map_one]) fun x => ?_)⟩
    rcases B.aux_sym_6874 β u with a | a <;> rw [aux_sym_4059.1 (aux_sym_7137 (dvd_mul_left N 2) a)] <;> simp
  have nm : ∀ i, (fun y => aux_sym_9136 N (t y) i) ∈ AuxStruct23.aux_sym_5355 D := fun i => h.aux_sym_5355 ht fr aux_sym_4243 (f := fun τ => aux_sym_9136 N τ i) (B.aux_sym_5811 i)
    (AuxNs383.AuxNs1725.norm_lem_25 aux_sym_4350 aux_sym_9701 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ aux_sym_5808 g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  have aux_sym_5923 : ∀ M, D.aux_sym_5807 M ≤ Φ.range := fun M γ u =>
    let ⟨β, a⟩ := h.aux_sym_2719 aux_sym_1247 l1 (aux_decl_416 lv u); ⟨β, Units.ext ((f2 β).aux_lem_361 h.inj (aux_eq_lem_14113 _) a)⟩
  have nz := (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (aux_sym_472 g N))).index_ne_zero
  have aux_sym_1545 := (Subgroup.index_antitone (Subgroup.le_comap_map Φ (aux_sym_472 g N))).trans aux_sym_9982
  rw [Subgroup.index_comap] at nz aux_sym_1545
  refine ⟨(aux_sym_472 g N).map Φ, p * e, r + 1, fun y => H y ^ (p * e), t, ⟨le.trans (Subgroup.closure_mono fun _ a =>
      ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 aux_sym_9946).trans (a.2 i j)⟩),
      Nat.pos_of_ne_zero fun z => nz (Subgroup.relIndex_eq_zero_of_le_right (aux_sym_5923 3) z),
      (Subgroup.relIndex_le_of_le_right (aux_sym_5923 3) nz).trans aux_sym_1545⟩,
    le_trans (by rw [hr]; exact le_of_eq (by ring)) (aux_sym_255 aux_sym_3389 aux_sym_8738 (up (aux_sym_9366.trans (le_trans (by nlinarith [Nat.mul_le_mul aux_sym_533 aux_sym_533]) aux_sym_1252)))), ht, fun y m => (H0 y m).1,
    ⟨mul_pos p0 e0, aux_sym_3759, aux_sym_9946, ⟨le, ⟨fun z => nz (Subgroup.relIndex_eq_zero_of_le_right (aux_sym_5923 N) z)⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (prod_lem_85 fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    have w := aux_sym_9404 β z τ m u a
    beta_reduce
    rw [← h.aux_sym_47 aux_sym_1247 (f2 β) m, ht τ m, ht _ (aux_sym_9078.aux_sym_918.aux_sym_9938 aux_sym_1247 β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := aux_sym_4537 (n0 τ m)
    have a' : ∀ i, aux_sym_9136 N τ' i * (H (π τ') ^ (p * e) * aux_sym_9136 N τ' c ^ r) = aux_sym_9136 N τ i * (z * (H (π τ) ^ (p * e) * aux_sym_9136 N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, aux_sym_3836, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have aux_sym_6713 := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (aux_sym_187 aux_sym_6713 (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 aux_sym_6713))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.aux_sym_47 aux_sym_1247 (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := aux_sym_4537 (n0 _ o.2)
    exact im y a (deriv_of_complex_eventually_lem_4 B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      complex_deriv_lem_22 a (h.aux_sym_6188 ht fr aux_sym_4243 i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (aux_sym_10745 (f := fun r => aux_sym_9136 N (t (y r))) (fun x => H (y x) ^ (p * e) * aux_sym_9136 N (t (y x)) c ^ r) (fun i => complex_deriv_lem_22 a (nm i).1)
        (((complex_deriv_lem_22 a h1.1).pow _).mul ((complex_deriv_lem_22 a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [aux_sym_3836] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.aux_sym_4076 τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → aux_sym_6119 g N => H y ^ (p * e) * ∏ l, aux_sym_9136 N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * aux_sym_9078.aux_sym_4076 N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, aux_sym_9078.aux_sym_4076]
    obtain ⟨l, hl⟩ := (aux_sym_74 ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.aux_sym_9417)
    have pc : ContinuousOn π (aux_sym_5808 g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (aux_sym_822 x)
        rw [h.aux_sym_822 x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (aux_sym_5336 v), aux_sym_5555.image_of_continuousOn (pc.mono aux_sym_5336), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := aux_sym_3657 S u x v (aux_sym_638 r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := aux_sym_4537 (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → aux_sym_6119 g N => H (π x) ^ (p * e) * ∏ l, aux_sym_9136 N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (aux_sym_9136 N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (aux_sym_9078.aux_sym_4076 N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖aux_sym_9136 N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.aux_sym_47 aux_sym_1247 (f2 β) (aux_sym_5336 v')⟩
end aux_sym_6671.aux_sym_2902.AuxNs2056
