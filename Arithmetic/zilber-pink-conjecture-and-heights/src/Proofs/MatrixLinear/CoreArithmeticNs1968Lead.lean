import Proofs.ArtinGalois.CoreArithmeticNs1968MatrixLinearNs1736
import Proofs.MatrixLinear.PolynomialRingsNs402CardSuppLe
import Proofs.ArtinGalois.PolynomialRingsNs402ArtinGaloisEq
import Proofs.CoreArithmetic.MatrixLinearNs2CoreArithmeticEqPart3
import Proofs.ArtinGalois.ArtinGaloisNs2568Mul
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968
open Matrix PureShimura.CoreArithmeticNs1734 PolynomialRingsNs606.PolynomialRingsNs402 ArtinGaloisNs2568

theorem ArtinGaloisNs2568.lead : CombinatoricsGraphNs888 := fun _ _ _ artinGaloisDef_144 z h =>
  ⟨_, Polynomial.leadingCoeff_ne_zero.2 artinGaloisDef_144, mvpoly_poly_card_le_lem_34 artinGaloisDef_144 z h _ (.inl rfl), mvpoly_poly_card_le_lem_34 artinGaloisDef_144 z h _ (.inr rfl)⟩

theorem IsSubmoduleMatrixMatrixIffPred : FinrankStruct40 := fun κ κ' _ _ 𝓡 => (finrank_exists_of_mvpoly_poly_lem ArtinGaloisNs2568.lead κ κ' 𝓡).elim fun c h => ⟨c + 1, fun x k X fd hX hx s => by
  obtain ⟨z, k', a, b, d, e, f⟩ := h x k X.exp fd (polynomial_rings_le_lem_14 hX) hx s
  exact ⟨z, k', a, b, d.trans (Nat.mul_le_mul_right _ c.le_succ), fun i => ⟨(e i).1, (e i).2.mono (exp_le_lem_398 hX _ c)⟩, f⟩⟩

namespace CoreArithmeticNs2808
variable {n l c : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l) (μ : Fin l → ℤ) (w : List (Fin n × Fin c)) (J : Set (Fin n))
def absDef_16 {A : Type} [CommRing A] (z : Fin c → A) : CoreArithmeticNs1920 n A := (w.map fun p => MatrixLinearNs1452.x H p.1 (z p.2)).prod
def PolynomialRingsNs756 : Set (MvPolynomial ((Fin n × Fin n) ⊕ Fin c) ℚ) := {f | ∃ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ ∧ f = absDef_16 H w (fun r => MvPolynomial.X (.inr r)) i j ∨
  i ∈ J ∧ f = (absDef_16 H w (fun r => MvPolynomial.X (.inr r)) * of fun i j => MvPolynomial.X (.inl (i, j)) : CoreArithmeticNs1920 n (MvPolynomial _ ℚ)) i j}
theorem mvpoly_poly_eq_of_lin_indep_lem_2 (M : CoreArithmeticNs1920 n ℂ) (z : Fin c → ℂ) : (∀ f ∈ PolynomialRingsNs756 H μ w J, MvPolynomial.aeval (Sum.elim (fun q : _ × _ => M q.1 q.2) z) f = 0) ↔
    CoreArithmeticNs3732 H μ (absDef_16 H w z) ∧ ∀ i ∈ J, ∀ j, (absDef_16 H w z * M) i j = 0 := by
  let φ := (MvPolynomial.aeval (R := ℚ) (Sum.elim (fun q : _ × _ => M q.1 q.2) z)).toRingHom
  have a : φ.mapMatrix (absDef_16 H w fun r => MvPolynomial.X (.inr r)) = absDef_16 H w z := by
    rw [absDef_16, map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun p _ => (MatrixLinearNs1452.matrix_eq_lem_446 φ ((two_ne_zero' ℚ).isUnit.map (algebraMap ℚ _))
      _ _).trans (congrArg _ (MvPolynomial.aeval_X _ _)))
  have b : φ.mapMatrix (absDef_16 H w (fun r => MvPolynomial.X (.inr r)) * of fun i j => MvPolynomial.X (.inl (i, j))) = absDef_16 H w z * M := by
    rw [map_mul, a]
    exact congrArg _ (Matrix.ext fun i j => MvPolynomial.aeval_X _ _)
  rw [← b, ← a]
  refine ⟨fun h => ⟨fun i j k => h _ ⟨i, j, .inl ⟨k, rfl⟩⟩, fun i k j => h _ ⟨i, j, .inr ⟨k, rfl⟩⟩⟩, ?_⟩
  rintro ⟨h, h'⟩ _ ⟨i, j, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩
  exacts [h i j k, h' i k j]
theorem matrix_linear_mem_lem_1584 (h : ∀ p ∈ w, H.wt p.1 ≠ 0) (A : Subring ℂ) (z : Fin c → ℂ) (m : ∀ i, z i ∈ A) : absDef_16 H w z ∈ MatrixLinearNs1452.G H ⊤ A :=
  Submonoid.mem_sup_right (list_prod_mem fun _ k => by
    obtain ⟨p, k', rfl⟩ := List.mem_map.1 k
    exact Submonoid.subset_closure ⟨p.1, h p k', trivial, _, m _, rfl⟩)

theorem tor (R : ∀ i, H.wt i ≠ 0 → ∀ ν (u : ℂˣ) (a : ℂ), H.tensorPower ν u * MatrixLinearNs1452.x H i a = MatrixLinearNs1452.x H i ((u ^ (H.wt i ⬝ᵥ ν) : ℂˣ) * a) * H.tensorPower ν u)
    {t : CoreArithmeticNs1920 n ℂ} (m : t ∈ MatrixLinearNs1452.T H ⊤) : (∃ d, (∀ i, d i ≠ 0) ∧ t = diagonal d) ∧ ∀ s : List (Fin n × ℂ), (∀ p ∈ s, H.wt p.1 ≠ 0) →
      ∃ s' : List (Fin n × ℂ), s'.length = s.length ∧ (∀ p ∈ s', H.wt p.1 ≠ 0) ∧
        (s.map fun p => MatrixLinearNs1452.x H p.1 p.2).prod * t = t * (s'.map fun p => MatrixLinearNs1452.x H p.1 p.2).prod := by
  have : (∃ d, (∀ i, d i ≠ 0) ∧ t = diagonal d) ∧ ∀ i a, H.wt i ≠ 0 → ∃ a', MatrixLinearNs1452.x H i a * t = t * MatrixLinearNs1452.x H i a' := by
    unfold MatrixLinearNs1452.T at m
    induction m using Submonoid.closure_induction with
    | mem g k =>
      obtain ⟨ν, u, -, -, rfl⟩ := k
      exact ⟨⟨_, fun i => Units.ne_zero _, rfl⟩, fun i a k => ⟨(u ^ (H.wt i ⬝ᵥ ν))⁻¹.1 * a, by rw [R i k, Units.mul_inv_cancel_left]⟩⟩
    | one => exact ⟨⟨1, fun _ => one_ne_zero, rfl⟩, fun i a _ => ⟨a, by rw [mul_one, one_mul]⟩⟩
    | mul g g' _ _ a b =>
      obtain ⟨⟨d, d0, e⟩, a⟩ := a
      obtain ⟨⟨d', h_finrank_le_hyp_128, e'⟩, b⟩ := b
      refine ⟨⟨_, fun i => mul_ne_zero (d0 i) (h_finrank_le_hyp_128 i), by rw [e, e', diagonal_mul_diagonal]⟩, fun i x k => ?_⟩
      obtain ⟨x, a⟩ := a i x k
      obtain ⟨x, b⟩ := b i x k
      exact ⟨x, by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]⟩
  refine ⟨this.1, fun s h => ?_⟩
  induction s with
  | nil => exact ⟨[], rfl, h, by simp⟩
  | cons p s ih =>
    obtain ⟨s', a, b, e⟩ := ih fun q k => h q (List.mem_cons_of_mem _ k)
    obtain ⟨x, e'⟩ := this.2 p.1 p.2 (h p List.mem_cons_self)
    exact ⟨(p.1, x) :: s', congrArg (· + 1) a, List.forall_mem_cons.2 ⟨h p List.mem_cons_self, b⟩, by
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩
end CoreArithmeticNs2808

open CoreArithmeticNs2808 in
theorem val_exists_lem_92 : IsArtinGaloisExistsPred68 := fun s => by
  classical
  obtain ⟨c₀, -, IsSumEqZeroPred24⟩ := MatrixLinearNs1452.MatrixLinearNs2.core_arithmetic_eq_lem_20056 _ _ s.H s.hH.1
  obtain ⟨c₁, -, matrix_linear_iff_lem_120⟩ := MatrixLinearNs1452.ArtinGaloisNs688 _ _ s.H s.hH.1
  have ok : ∀ c, MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have R := (matrix_linear_iff_lem_120 ⊤ ℂ ⊤ (ok _)).2
  obtain ⟨c₂, pj⟩ := proj ArtinGaloisNs2568.lead (fun L _ _ => artin_galois_eq_lem_8568) (Fin 2) (Fin s.s.N)
  choose c hc using fun (w : List (Fin s.s.N × Fin c₀)) J => finrank_exists_of_mvpoly_poly_lem ArtinGaloisNs2568.lead _ _ (PolynomialRingsNs756 s.H s.μ w J)
  refine ⟨(c₂ + 1) * ((List.finite_length_le _ c₀).toFinset ×ˢ Finset.univ).sup c.uncurry + 1, c₀, fun k X L Λ q m fd hX hL g f e => ?_⟩
  obtain ⟨M, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := pj k _ L fd (polynomial_rings_le_lem_14 hX) hL g
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, t, wittMvpolyPolyDef_84, u4⟩ := IsSumEqZeroPred24 ⊤ ℂ ⊤ 1 trivial (ok _) 0 q m (by rwa [MatrixLinearNs1452.core_arithmetic_eq_lem_22838, MatrixLinearNs1452.core_arithmetic_eq_lem_22838, one_mul, mul_one])
  obtain ⟨⟨d, d0, rfl⟩, T⟩ := tor s.H (fun i k => (R.2 i k).2.2.1) wittMvpolyPolyDef_84
  obtain ⟨u', v1, v2, v3⟩ := T u fun p k => (core_arithmetic_eq_lem_20322 p k).1
  obtain ⟨w, z, rfl⟩ := IsArtinGaloisLtPred2 u' (v1.trans_le u1)
  rw [v3, List.map_map] at u4
  rw [List.length_map] at v1
  have polynomial_rings_lt_lem_158 : ∀ p ∈ w, s.H.wt p.1 ≠ 0 := fun p k => v2 _ (List.mem_map_of_mem k)
  have convexMeasureDef_662 : ∀ a, a ∈ contDef_50 s Λ ↔ a ∈ Submodule.pi {i | s.H.wt i ∉ Λ} fun _ => (⊥ : Submodule ℂ ℂ) := fun a =>
    forall_congr' fun i => not_imp_comm
  obtain ⟨b, k', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := hc w {i | s.H.wt i ∉ Λ} (fun q => M q.1 q.2) k _ fd
    ((polynomial_rings_le_lem_14 hX).trans (le_self_pow₀ (by linarith [polynomial_rings_le_lem_14 hX]) c₂.succ_ne_zero)) (fun q => m1 _ _) ⟨z, (mvpoly_poly_eq_of_lin_indep_lem_2 _ _ _ _ _ _).2
      ⟨fun i j h => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans ((congrFun₂ u4 i j).symm.trans (f i j h)))).resolve_left (d0 i),
        fun i h j => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans (by
          rw [← mul_assoc, show diagonal d * absDef_16 s.H w z = q from u4.symm]
          exact (convexMeasureDef_662 _).1 ((e fun r => M r j).2 fun l => funext fun r => congrFun₂ (log_sum_prod_exists_lem l) r j) i h))).resolve_left (d0 i)⟩⟩
  rw [mvpoly_poly_eq_of_lin_indep_lem_2] at linear_recurrence_eq_lem_372
  have cl := Finset.le_sup (f := c.uncurry) (Finset.mk_mem_product ((List.finite_length_le _ c₀).mem_toFinset.2 (v1.trans_le u1))
    (Finset.mem_univ {i | s.H.wt i ∉ Λ}))
  have matrixLinearDef_962 : ∀ v, (∀ l, L l *ᵥ v = 0) → absDef_16 s.H w b *ᵥ v ∈ contDef_50 s Λ := fun v h => (convexMeasureDef_662 _).2 fun i a => by
    rw [← abelian_heights_eq_lem_2914 v h, mulVec_mulVec]
    exact (Submodule.mem_bot ℂ).2 (Finset.sum_eq_zero (s := .univ) fun j _ => mul_eq_zero_of_left (linear_recurrence_eq_lem_372.2 i a j) (v j))
  refine ⟨k', b, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320.trans (Nat.mul_le_mul_right _ (cl.trans ((Nat.le_mul_of_pos_left _ c₂.succ_pos).trans (Nat.le_succ _)))),
    fun i => ⟨(linear_recurrence_eq_lem_844 i).1, ArtinGaloisNs1780.mono (ArtinGaloisNs1780.up (polynomial_rings_le_lem_14 hX) (Nat.mul_le_mul_left _ cl) (by rw [pow_mul]; exact (linear_recurrence_eq_lem_844 i).2)) (exp_le_lem_398 hX _ _)⟩,
    _, matrix_linear_mem_lem_1584 _ w polynomial_rings_lt_lem_158 _ b fun i => Subring.subset_closure ⟨i, rfl⟩, linear_recurrence_eq_lem_372.1, fun v => ⟨fun h => (e v).1 ((convexMeasureDef_662 _).2 (artin_galois_mem_of_submodule_matrix_lem (R.1 q m).1.1
      (R.1 _ (matrix_linear_mem_lem_1584 _ w polynomial_rings_lt_lem_158 ⊤ b fun _ => trivial)).1.1 _ (fun v a => (convexMeasureDef_662 _).1 (matrixLinearDef_962 v ((e v).1 ((convexMeasureDef_662 _).2 a)))) v ((convexMeasureDef_662 _).1 h))), matrixLinearDef_962 v⟩⟩
end PureShimura.CoreArithmeticNs1968
