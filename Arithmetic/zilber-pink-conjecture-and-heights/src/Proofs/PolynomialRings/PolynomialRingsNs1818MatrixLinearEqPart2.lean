import Proofs.PolynomialRings.PolynomialRingsNs1818MatrixLinearEq

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.C.PolynomialRingsNs1818
open Matrix MvPolynomial PureShimura PureShimura.MatrixLinearNs2048 PureShimura.MatrixLinearNs2048.P PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 AlgebraicNumbers ArtinGaloisNs300)
open M (polynomial_rings_eq_lem_4492 MatrixLinearNs14 ArtinGaloisNs2070 IsMultiplicativeSpectrumPoint IsMatrixLinearEqPred1538)
theorem matrix_linear_eq_lem_11242 {s : Sc} {j k : ℕ} {α β γ : Type} [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℂ β] [MatrixLinearNs44 ℂ γ] {a : α} {u : β} (r1 : IsMatrixLinearEqPred1538 s.F) (f : β → γ)
    [h : PolynomialRingsNs782 ℂ s (fun p : (α × β) × ℂ => f p.1.2) j] (hu : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) a u) (l : j + 2 ≤ k := by omega) : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (k + 1)) a (f u) := fun x =>
  core_arithmetic_eq_lem_154 r1 (fun u t => t - MatrixLinearNs44.e (K := ℂ) (f u) x) (h := CoreArithmeticNs226.core_arithmetic_prop_lem_12 (i := j) (j := j) (h := CoreArithmeticNs226.snd (h := CoreArithmeticNs226.id' (h := ⟨h.p.c⟩))) (h' := ⟨h.p.c, K.P.co h.p.h x⟩))
    hu (sub_self _) ⟨MatrixLinearNs44.e (K := ℂ) (f u) x + 1, by simp⟩ (by omega) ()
theorem norm_abs_exists_lem_4 {A : Type} [CommRing A] {N n : ℕ} {P : MatrixLinearNs1610 A N n} (ok : P.ConvexMeasureSitesNs2) (i : Fin n) (r : IsPolynomialRingsEqPred490 N A) :
    (of fun j => (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j) = (of fun j => r ᵥ* P.c j).map (P.d i) + (of fun j => r ᵥ* P.c j) * P.Γ i +
      (P.Γ i)ᵀ * of fun j => r ᵥ* P.c j := Matrix.ext fun j => congrFun <| by
  have a : P.d i ∘ (r ᵥ* P.c j) = (P.d i ∘ r) ᵥ* P.c j + r ᵥ* (P.c j).map (P.d i) := funext fun k => by
    simp [vecMul, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]
  have b : (P.Γ i)ᵀ j ᵥ* (of fun j => r ᵥ* P.c j) = r ᵥ* cont_eq_lem_14 P.c ((P.Γ i)ᵀ j) := funext fun k => by
    simp only [vecMul, dotProduct, cont_eq_lem_14, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, Finset.mul_sum, mul_left_comm (r _)]
    exact Finset.sum_comm
  change (_ + _) ᵥ* P.c j = P.d i ∘ (r ᵥ* P.c j) + (r ᵥ* P.c j) ᵥ* P.Γ i + (P.Γ i)ᵀ j ᵥ* of fun j => r ᵥ* P.c j
  rw [a, b, add_vecMul, vecMul_vecMul, vecMul_vecMul, eq_add_of_sub_eq (ok.deriv_sum_eq_of_coeff_lem i j), vecMul_add, vecMul_add]
  abel
theorem abs_exists_lem_214 {n : ℕ} : ∀ w : List (Fin n), w.length ≤ 3 → ∃ u, ∀ b, absDef_16 (u, b) = w := fun
  | [], _ => ⟨![none, none, none], fun _ => rfl⟩
  | [i], _ => ⟨![some i, none, none], fun _ => rfl⟩
  | [i, j], _ => ⟨![some i, some j, none], fun _ => rfl⟩
  | [i, j, k], _ => ⟨![some i, some j, some k], fun _ => rfl⟩
variable {F : ℕ → ℕ} {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {R n N : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
theorem polynomial_rings_eq_lem_590 (m0 : MatrixLinearNs14 m R) {f} (h : IsMultiplicativeSpectrumPoint m R f) (x) : ArtinGaloisNs2632 ℂ (A 1 R) (polynomial_rings_eq_lem_4492 m x) (T.ev x f) := by
  classical
  obtain ⟨P, p, rfl⟩ := h
  exact poly_nat_deg_eq_lem_22 m0.1 m0.2.1 (P := map (algebraMap AlgebraicNumbers ℂ) P) (Q := C ((1 : ℤ) : ℂ)) ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun α => by
    rw [coeff_map]; exact K.P.coeff_ne_zero_lem_18 _ (p.2 α)⟩ (mvpoly_poly_le_lem_318 (polynomial_rings_le_of_abs_lem_8 (Int.ofNat_le.2 (K.P.IsCoreArithmeticEqPred2 m0.1 (k := 1))) (K.P.IsCoreArithmeticEqPred2 m0.1))) (by simp)
      (by rw [eval_C, Int.cast_one, mul_one, eval_map, comp_aeval_apply]; rfl)

theorem computable_eq_lem_18 (g : PolynomialRingsNs712 F) (r1 : IsMatrixLinearEqPred1538 F) (en : M.IsMatrixLinearExistsPred330 F) (matrix_linear_exists_lem_470 : IsMvpolyPolyTotDegExistsPred8 F) (abs_ne_zero_lem_140 : IsValNeZeroPred12 F) (kl : IsSumEqPred50) {D : PolynomialRingsNs280} {o : ArtinGaloisNs300 T D} {K : MatrixLinearNs826.CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {ψ}
    {a₀ a : MatrixLinearNs1998 m n} {c₀ c : MatrixLinearNs2048.MatrixLinearNs44 μ n} {L : Subring T.F} {P : MatrixLinearNs1610 L N n} {𝓔 e e' f} {v v' : List (Fin n)}
    {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (ms : ArtinGaloisNs2070 m R) (abs_exists_lem_148 : IsMatrixLinearExistsPred478 μ o m ψ) (gp : CoreArithmeticNs4008 ξ ε)
    (h₀ : ∀ b, ψ (a₀.t b) = c₀.t b ∧ ∀ f, ψ (a₀.d b f) = c₀.δ b (ψ f)) (h : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f))
    (i₀ : a₀.ArtinGaloisNs846 ξ) (ia : a.ArtinGaloisNs846 ξ) (hN : N ≤ R) (ok : P.ConvexMeasureSitesNs2) (hs : a₀.ConvexMeasureNs74 P) (re : Real c₀ P (ψ.comp L.subtype) 𝓔)
    (hw : ∀ i, List.length (w i) ≤ 2 ∧ P.mvpoly_poly_ideal_eq_zero_lem_10 (w i) (b i) = Pi.single i 1) (rj : ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (of fun (u : ArtinGaloisJoinNs n) k => ε (P.mvpoly_poly_ideal_eq_zero_lem_10 (absDef_16 u) u.2 k)))
    (l : v.length ≤ 3) (l' : v'.length ≤ 3) (hf : ψ f = matrixMatrixDef_4 c v e v' e') (matrix_linear_eventually_lem_124 : ArtinGaloisNs2824 R m a (fun _ => True) f) :
    ArtinGaloisNs2824 (F^[50] R) m a (IsMultiplicativeSpectrumPoint m (F^[50] R)) f := by
  obtain ⟨s, rfl, zmodDef_400, a2, a1, h_eq_hyp_860⟩ : ∃ s : Sc, s.F = F ∧ (∀ k, R ≤ s.convex_measure_le_lem_54 k) ∧ (∀ x, A 2 x ≤ s.F x) ∧ A 1 R ≤ s.convex_measure_le_lem_54 1 ∧ s.convex_measure_le_lem_54 50 = F^[50] R :=
    ⟨coreArithmeticDef_1832 g ms.1.1, rfl, fun _ => (coreArithmeticDef_1832 g ms.1.1).up (i := 0), core_arithmetic_le_lem_2526 g (n := 1) (by omega), core_arithmetic_le_lem_2526 g (n := 1) (by omega) R, rfl⟩
  obtain ⟨d, d1, Φ, d2, -, d3, core_arithmetic_le_lem_3474⟩ := matrix_linear_eventually_lem_124
  obtain ⟨p, hp⟩ := abs_exists_lem_214 v l
  obtain ⟨p', hp'⟩ := abs_exists_lem_214 v' l'
  obtain ⟨η, he, hε⟩ := polynomial_rings_eq_lem_1476 gp
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := kl D K μ n c₀ N L P _ 𝓔 re
  have := CoreArithmeticNs1070.mk (ms.1.2.1.trans (zmodDef_400 0))
  have := CoreArithmeticNs1070.mk (a.hn.trans_le (ms.1.2.2.2.1.trans (zmodDef_400 0)))
  have := CoreArithmeticNs1070.mk (hN.trans (zmodDef_400 0))
  have := CoreArithmeticNs1070.mk (d1.trans (zmodDef_400 0))
  have en := fun k => en T m _ (polynomial_rings_le_lem_500 ms.1 (zmodDef_400 k))
  let φ := ε.comp L.subtype
  have matrix_linear_eq_of_matrix_lem_1076 : ∀ w b, w.length ≤ 3 → ∀ k, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) (polynomial_rings_eq_lem_4492 m ξ) fun i => φ (P.mvpoly_poly_ideal_eq_zero_lem_10 w b i) := fun w b q k => by
    obtain ⟨u, q⟩ := abs_exists_lem_214 w q
    rw [← q b]; exact matrix_linear_eq_lem_7370 (fun j => rj ((u, b), j)) (zmodDef_400 k)
  have h_step_hyp_37128 : ∀ i k, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) (polynomial_rings_eq_lem_4492 m ξ) ((P.Γ i).map φ) := fun i k => polynomial_rings_eq_lem_1738 fun r => by
    have := matrix_linear_eq_of_matrix_lem_1076 (i :: w r) (b r) (Nat.succ_le_succ (hw r).1) k
    rwa [show P.mvpoly_poly_ideal_eq_zero_lem_10 (i :: w r) (b r) = P.Γ i r from Eq.trans (congrArg (fun x => P.d i ∘ x + x ᵥ* P.Γ i) (hw r).2) (funext fun j => by
      simp [Pi.single_apply, apply_ite (P.d i)])] at this
  have mvpolyPolyIdealDef_142 : ∀ k i (x : L), ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) (polynomial_rings_eq_lem_4492 m ξ) (ε x) → ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (k + 1)) (polynomial_rings_eq_lem_4492 m ξ) (ε (P.d i x)) := fun k i x q => by
    rw [(hs i).2, s.computable_eq_lem_30]; exact matrix_linear_exists_lem_470 T m _ (polynomial_rings_le_lem_500 ms.1 (zmodDef_400 k)) ξ ε gp n a₀ i x i₀ q
  have tt : ∀ w b, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (2 * List.length w + 26)) (polynomial_rings_eq_lem_4492 m ξ) ((of fun j => P.mvpoly_poly_ideal_eq_zero_lem_10 w b ᵥ* P.c j).map φ) := fun w b => by
    induction w with
    | nil =>
      convert matrix_linear_eq_lem_11242 r1 (fun (q : (Fin n → Fin N → ℂ) × (Fin n → Fin N → ℂ)) => of fun j k => ∑ i, (q.1 i k * q.2 i j - q.1 i j * q.2 i k))
        (polynomial_rings_eq_lem_4326 (polynomial_rings_eq_lem_1738 fun i => matrix_linear_eq_of_matrix_lem_1076 [] i (by simp) 25) (polynomial_rings_eq_lem_1738 fun i => matrix_linear_eq_of_matrix_lem_1076 [i] b (by simp) 25)) using 1
      exact Matrix.ext fun j k => (congrArg φ ((ψ.injective.comp Subtype.val_injective) (linear_recurrence_eq_lem_500 b j k))).trans (by
        simp only [map_sum, map_sub, map_mul]; rfl)
    | cons i w ih =>
      rw [show P.mvpoly_poly_ideal_eq_zero_lem_10 (i :: w) b = P.d i ∘ P.mvpoly_poly_ideal_eq_zero_lem_10 w b + P.mvpoly_poly_ideal_eq_zero_lem_10 w b ᵥ* P.Γ i from rfl, norm_abs_exists_lem_4 ok]
      generalize (of fun j => P.mvpoly_poly_ideal_eq_zero_lem_10 w b ᵥ* P.c j) = t at ih ⊢
      have u : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (2 * w.length + 26 + 1)) (polynomial_rings_eq_lem_4492 m ξ) ((t.map (P.d i)).map φ) := fun p => mvpolyPolyIdealDef_142 _ i (t p.1 p.2.1) (fun _ => ih p) ()
      rw [Matrix.map_add _ (map_add φ), Matrix.map_add _ (map_add φ), Matrix.map_mul, Matrix.map_mul, transpose_map]
      have := matrix_linear_eq_lem_11242 r1 (fun q : CoreArithmeticNs1920 N ℂ × CoreArithmeticNs1920 N ℂ × CoreArithmeticNs1920 N ℂ => q.1 + q.2.1 * q.2.2 + q.2.2ᵀ * q.2.1) (polynomial_rings_eq_lem_4326 u (polynomial_rings_eq_lem_4326 (matrix_linear_eq_lem_7370 ih s.up) (h_step_hyp_37128 i _)))
      dsimp only at this
      exact matrix_linear_eq_lem_7370 this (s.up (by rw [List.length_cons]; omega))
  have prod_eq_of_matrix_sum_lem : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 30) (polynomial_rings_eq_lem_4492 m ξ) fun j => (P.c j).map φ := polynomial_rings_eq_lem_1738 fun j => polynomial_rings_eq_lem_1738 fun i => by
    have := matrix_linear_eq_lem_7370 (tt (w i) (b i)) (s.up (j := 30) (by have := (hw i).1; omega))
    simp only [(hw i).2, single_one_vecMul] at this
    exact fun k => this (j, k)
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2⟩ : ∃ Y : CoreArithmeticNs1920 N T.F, (of fun i j => ((P.c i * P.c j).trace : T.F)) * Y = 1 ∧ 𝓔 * (matrix_linear_mem_lem_2370 D.L μ.M)⁻¹ * 𝓔ᵀ = Y.map ψ := by
    have u := mul_nonsing_inv (of fun i j => ((P.c i * P.c j).trace : T.F)) (Ne.isUnit fun z => (isUnit_det_of_left_inverse linear_recurrence_eq_lem_486).ne_zero
      (((congrArg ψ z).symm.trans (ψ.map_det _)).symm.trans (map_zero ψ)))
    exact ⟨_, u, left_inv_eq_right_inv linear_recurrence_eq_lem_486 ((map_mul ψ.mapMatrix _ _).symm.trans ((congrArg _ u).trans (map_one _)))⟩
  have artinGaloisDef_682 : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 33) (polynomial_rings_eq_lem_4492 m ξ) (Y.map ε) := polynomial_rings_eq_lem_1738 fun i => polynomial_rings_eq_lem_1738 fun j => artin_galois_eq_lem_2288 r1 a2 (k := 31) (fun i j => by
    convert matrix_linear_eq_lem_11242 r1 (fun q : Fin N → CoreArithmeticNs1920 N ℂ => (q i * q j).trace) prod_eq_of_matrix_sum_lem using 1
    exact (AddMonoidHom.map_trace φ _).trans (congrArg _ Matrix.map_mul)) ((map_mul ε.mapMatrix _ _).symm.trans ((congrArg _ core_arithmetic_le_lem_1694).trans (map_one _))) i j
  have witt_subspace_eq_lem_336 : CoreArithmeticNs3762.coeff_deg_sum_mem_lem (o.mat 1) = 1 := (congrArg _ (map_one _)).trans (map_one (Rat.castHom ℂ).mapMatrix)
  obtain ⟨κ, t1, -, t2⟩ := abs_ne_zero_lem_140 T m _ (polynomial_rings_le_lem_500 ms.1 (zmodDef_400 10)) ξ ε gp D o K μ ψ n a₀ a c₀ c 1 .refl abs_exists_lem_148
    (fun b => ⟨(h₀ b).1, (h b).1, fun f => ⟨(h₀ b).2 f, (h b).2 f⟩⟩) (fun x => ⟨fun y => by rw [witt_subspace_eq_lem_336, one_mulVec]; rfl, fun y _ => by
      rw [map_one, PureShimura.L.matrix_eq_lem_870, one_mulVec]; exact ⟨Iff.rfl, fun _ => rfl⟩⟩)
    (fun j => by rw [inv_one, map_one]; exact s.computable_eq_lem_30 9 ▸ (en 9 _).1 ξ gp.1 (matrix_linear_eq_lem_13836 j)) i₀ ia
  obtain ⟨X, hX⟩ : ∃ X, X = of κ * of fun (u : ArtinGaloisJoinNs n) k => (P.mvpoly_poly_ideal_eq_zero_lem_10 (absDef_16 u) u.2 k : T.F) := ⟨_, rfl⟩
  have matrix_linear_le_lem_2088 : ∀ u, c.row (absDef_16 u) u.2 = (X.map ψ * 𝓔) u := fun u => by
    have := t2 u
    rw [witt_subspace_eq_lem_336, Matrix.map_one _ (map_zero _) (map_one _), vecMul_one] at this
    rw [hX, Matrix.map_mul, Matrix.mul_assoc]
    exact this.trans (funext fun k => (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun u _ => congrArg _ (congrFun (matrix_linear_eq_lem_6964 re _ _) k).symm))
  have matrix_linear_lt_lem_352 : f = (X * Y * Xᵀ) (p, e) (p', e') := ψ.injective (by
    rw [hf, matrixMatrixDef_4, ← hp e, ← hp' e', matrix_linear_le_lem_2088 (p, e), matrix_linear_le_lem_2088 (p', e'), dotProduct_mulVec]
    refine congrFun₂ (show X.map ψ * 𝓔 * (matrix_linear_mem_lem_2370 D.L μ.M)⁻¹ * (X.map ψ * 𝓔)ᵀ = (X * Y * Xᵀ).map ψ from ?_) (p, e) (p', e')
    simp only [Matrix.map_mul, transpose_map, ← y2, transpose_mul, Matrix.mul_assoc])
  have matrix_linear_eq_lem_12402 : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 34) (polynomial_rings_eq_lem_4492 m ξ) (ε f) := by
    convert matrix_linear_eq_lem_11242 r1 (fun q : Matrix (ArtinGaloisJoinNs n) (ArtinGaloisJoinNs n) ℂ × Matrix (ArtinGaloisJoinNs n) (Fin N) ℂ × CoreArithmeticNs1920 N ℂ => (q.1 * q.2.1 * q.2.2 * (q.1 * q.2.1)ᵀ) (p, e) (p', e'))
      (polynomial_rings_eq_lem_4326 (u := (of κ).map ε) (matrix_linear_eq_lem_7370 t1 ((s.computable_eq_lem_30 10).ge.trans s.up)) (polynomial_rings_eq_lem_4326 (matrix_linear_eq_lem_7370 rj (zmodDef_400 33)) artinGaloisDef_682)) using 1
    refine (congrArg ε matrix_linear_lt_lem_352).trans (congrFun₂ (show (X * Y * Xᵀ).map ε = _ from ?_) _ _)
    simp only [hX, Matrix.map_mul, transpose_map]; rfl
  have matrix_linear_prop_lem_1706 : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 35) (polynomial_rings_eq_lem_4492 m ξ) (T.ev ξ Φ) := by
    rw [← he, ← core_arithmetic_le_lem_3474, map_mul η, map_pow η, he, hε, map_mul (T.ev ξ)]
    have := matrix_linear_eq_lem_11242 r1 (fun q : ℂ × ℂ × ℂ => q.1 * (q.2.1 * q.2.2) ^ d) (polynomial_rings_eq_lem_4326 matrix_linear_eq_lem_12402 (polynomial_rings_eq_lem_4326 (matrix_linear_eq_lem_13836 (z := polynomial_rings_eq_lem_4492 m ξ) (a.I 0))
      (matrix_linear_eq_lem_7370 (polynomial_rings_eq_lem_590 ms.1 (ms.2 a.I) ξ) (a1.trans s.up))))
    exact this
  have := CoreArithmeticNs1070.mk (ms.1.2.2.2.1.trans (zmodDef_400 0))
  have := CoreArithmeticNs1070.mk (ms.1.2.2.2.2.1.trans (zmodDef_400 0))
  exact ⟨d, d1.trans ((zmodDef_400 50).trans_eq h_eq_hyp_860), Φ, d2, (((en 36 Φ).2 (s.computable_eq_lem_30 35 ▸ (en 35 Φ).1 ξ gp.1 matrix_linear_prop_lem_1706)).2.2.1 _ (absDef s _ _) d3 d2).imp fun _ q =>
    ⟨polynomial_rings_eq_lem_1320 q.1 ((s.computable_eq_lem_30 36).ge.trans (s.up.trans_eq h_eq_hyp_860)), q.2⟩, d3, core_arithmetic_le_lem_3474⟩

end PureShimuraBounds.C.PolynomialRingsNs1818
