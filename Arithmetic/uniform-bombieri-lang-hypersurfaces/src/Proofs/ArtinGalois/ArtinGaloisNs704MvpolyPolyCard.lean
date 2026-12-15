import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.MatrixLinearNs2212Mono
import Proofs.ArtinGalois.ArtinGaloisNs704Term
set_option autoImplicit false
open MvPolynomial IntermediateField ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2964
open Fintype (card)
open scoped Classical
noncomputable section

namespace MatrixLinearNs2212.K.ArtinGaloisNs704
variable {K σ κ : Type} [Field K] [Algebra ArtinGaloisStruct462 K] {g : ℕ}
theorem mvpoly_poly_card_le_lem_2 (p q : κ → MvPolynomial σ ArtinGaloisStruct462) (P : MvPolynomial κ ArtinGaloisStruct462) : ∃ D Q : MvPolynomial σ ArtinGaloisStruct462, ∀ (L : Type) [Field L] [Algebra ArtinGaloisStruct462 L]
    (z : σ → L) (w : κ → L), (∀ l, aeval z (q l) ≠ 0 ∧ aeval z (q l) * w l = aeval z (p l)) → aeval z D ≠ 0 ∧ aeval z D * aeval w P = aeval z Q := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨1, MvPolynomial.C c, fun L _ _ z w _ => by simp⟩
  | add P P' a b =>
    obtain ⟨⟨D, Q, a⟩, D', Q', b⟩ := And.intro a b
    refine ⟨D * D', D' * Q + D * Q', fun L _ _ z w h => ?_⟩
    simp only [map_mul, map_add]
    exact ⟨mul_ne_zero (a L z w h).1 (b L z w h).1, by rw [← (a L z w h).2, ← (b L z w h).2]; ring⟩
  | mul_X P l a =>
    obtain ⟨D, Q, a⟩ := a
    refine ⟨D * q l, Q * p l, fun L _ _ z w h => ?_⟩
    simp only [map_mul, aeval_X]
    exact ⟨mul_ne_zero (a L z w h).1 (h l).1, by rw [← (a L z w h).2, ← (h l).2]; ring⟩
variable [Fintype σ]
theorem IsCoreArithmeticEqPred2 (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) (c : card σ + 2 ≤ g) {P Q : MvPolynomial σ ArtinGaloisStruct462} (p : PolynomialRingsNs8 g P) (q : PolynomialRingsNs8 g Q) :
    PolynomialRingsNs8 (U 1 g) (P + Q) ∧ PolynomialRingsNs8 (U 1 g) (P * Q) := by
  have := (matrix_linear_eq_of_mvpoly_poly_lem_274 ArtinGaloisStruct462 σ (Fin 2) g (by rwa [Fintype.card_fin])).2.1 ![P, Q] (Fin.forall_fin_two.2 ⟨p, q⟩)
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at this
  exact this
theorem submodule_lt_lem (cmp : IsMatrixLinearEqPred1446) (c : card σ ≤ g) (mvpolyPolySuppDef_90 : ∀ p : Ideal (MvPolynomial σ ArtinGaloisStruct462), p.IsPrime → ∃ z : σ → K, polyIdealPrimeDef ArtinGaloisStruct462 z = p)
    {S : Set (σ → K)} (d : CoreArithmeticNs2824 g S) {z : σ → K} (m : z ∈ S) (h : ∀ z' ∈ S, polyIdealPrimeDef ArtinGaloisStruct462 z' ≤ polyIdealPrimeDef ArtinGaloisStruct462 z → polyIdealPrimeDef ArtinGaloisStruct462 z ≤ polyIdealPrimeDef ArtinGaloisStruct462 z') :
    ArtinGaloisNs164 (U 20 g) (polyIdealPrimeDef ArtinGaloisStruct462 z) := by
  obtain ⟨p, a, b, l, e⟩ := cmp K σ Empty g (by simpa using c) S z d m
  obtain ⟨z', rfl⟩ := mvpolyPolySuppDef_90 p a
  rw [← le_antisymm l (h z' (e z' (CoreArithmeticNs4008.self z')) l)]
  exact b
theorem all (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) (c : card σ ≤ g) (N : Submonoid (MvPolynomial σ ArtinGaloisStruct462)) : ∃ P ∈ N, PolynomialRingsNs8 (U 2 g) P ∧ ∀ Q ∈ N, Q ≠ 0 → PolynomialRingsNs8 g Q → Q ∣ P := by
  obtain ⟨F, a, b, d, e⟩ := card_le_of_mvpoly_poly_lem_20 (g := g) (matrix_linear_eq_of_mvpoly_poly_lem_274 ArtinGaloisStruct462 σ Empty g (by simpa using c)).2.2.2.1
    (fun i l => mvpoly_poly_le_lem_318 (Nat.zero_lt_of_lt l) (Int.cast_natCast (R := ArtinGaloisStruct462) i ▸ artin_galois_le_lem_1626 (q := i) l)) N
  exact ⟨_, d, ((matrix_linear_eq_of_mvpoly_poly_lem_274 ArtinGaloisStruct462 σ F (U 1 g) (by rw [Fintype.card_coe]; omega)).2.1 Subtype.val fun l =>
    PolynomialRingsNs8.mono (b l.1 l.2) (core_arithmetic_le_lem_1462 1 g)).2.mono (MatrixLinearNs192 (b := 1) le_rfl), e⟩
variable [Fintype κ]
theorem proj (matrixMatrixDef_114 : MatrixLinearNs502) [i : IsAlgClosed K] (c : card κ + card σ ≤ g) (R : (κ → K) → (σ → K) → Prop)
    (h : ∀ w z w' z', CoreArithmeticNs3798 g (Sum.elim w z) (Sum.elim w' z') → R w z → R w' z') : CoreArithmeticNs2824 (U 9 g) {w | ∃ z, R w z} :=
  fun w w' s ⟨z, r⟩ => ((matrixMatrixDef_114 K κ σ g c i).1 K w w' z s).imp fun z' e => h w z w' z' e r
theorem IsAbsExistsPred156 (cmp : IsMatrixLinearEqPred1446) (matrixMatrixDef_114 : MatrixLinearNs502) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) (c : card σ + card κ ≤ g) (a : σ → K) (b : κ → K) (h : CoreArithmeticNs930 g a)
    (q : ∀ l, PolynomialRingsNs2 g a (b l)) : CoreArithmeticNs930 (U 35 g) b := by
  obtain ⟨L, _, _, _, _, _, -, mvpolyPolySuppDef_90⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 ArtinGaloisStruct462 K
  choose p q p1 witt_subspace_eq_lem_336 n e using q
  let j := IsScalarTower.toAlgHom ArtinGaloisStruct462 K L
  have ev : ∀ {τ : Type} (z : τ → K) (P : MvPolynomial τ ArtinGaloisStruct462), aeval (j ∘ z) P = j (aeval z P) := fun z P => (comp_aeval_apply z j P).symm
  have mvpolyPolyAbsDef_78 : ∀ {τ : Type} (z : τ → K), polyIdealPrimeDef ArtinGaloisStruct462 (j ∘ z) = polyIdealPrimeDef ArtinGaloisStruct462 z := fun z => Ideal.ext fun P =>
    show aeval (j ∘ z) P = 0 ↔ aeval z P = 0 by rw [ev, map_eq_zero]
  have g1 : g + 65536 ≤ U 1 g := core_arithmetic_le_lem_4548 0 g
  have coreArithmeticDef_2204 := core_arithmetic_le_lem_1462 3 g
  have polynomial_rings_prop_lem_664 := proj (K := L) (κ := κ) (σ := σ) (g := U 3 g) matrixMatrixDef_114 (by omega) (fun w z => polyIdealPrimeDef ArtinGaloisStruct462 a ≤ polyIdealPrimeDef ArtinGaloisStruct462 z ∧
      ∀ l, aeval z (q l) ≠ 0 ∧ aeval z (q l) * w l = aeval z (p l)) fun w z w' z' s r => by
    have t : ∀ P : MvPolynomial σ ArtinGaloisStruct462, PolynomialRingsNs8 g P → PolynomialRingsNs8 (U 1 g) (rename Sum.inr P : MvPolynomial (κ ⊕ σ) ArtinGaloisStruct462) := fun P u =>
      (u.mono (core_arithmetic_le_lem_1462 1 g)).core_arithmetic_eq_lem_22754 (by omega) Sum.inr_injective
    have u : ∀ P : MvPolynomial σ ArtinGaloisStruct462, PolynomialRingsNs8 g P → (aeval z P = 0 ↔ aeval z' P = 0) := fun P v => by
      simpa only [aeval_rename, Sum.elim_comp_inr] using s _ ((t P v).mono (core_arithmetic_le_lem_1444 (by omega) le_rfl))
    refine ⟨h.2.le fun P m v => (u P v).1 (r.1 m), fun l => ⟨mt (u _ (witt_subspace_eq_lem_336 l)).2 (r.2 l).1, ?_⟩⟩
    have cc : card (κ ⊕ σ) + 2 ≤ U 1 g := by rw [Fintype.card_sum]; omega
    have := s _ ((IsCoreArithmeticEqPred2 matrix_linear_eq_of_mvpoly_poly_lem_274 (cc.trans (core_arithmetic_le_lem_1462 1 _)) (IsCoreArithmeticEqPred2 matrix_linear_eq_of_mvpoly_poly_lem_274 cc (t _ (witt_subspace_eq_lem_336 l)) (mvpoly_poly_eq_lem_2430 (by omega) (.inl l))).2
      (IsCoreArithmeticEqPred2 matrix_linear_eq_of_mvpoly_poly_lem_274 cc (mvpoly_poly_le_lem_318 (by omega) (artin_galois_le_lem_1626 (q := -1) (by omega))) (t _ (p1 l))).2).1.mono (MatrixLinearNs192 (b := 2) (MatrixLinearNs192 (b := 1) le_rfl)))
    simp only [map_add, map_mul, aeval_rename, Sum.elim_comp_inr, aeval_X, Sum.elim_inl, Int.cast_neg, Int.cast_one, map_neg, map_one,
      neg_one_mul, add_neg_eq_zero] at this
    exact this.1 (r.2 l).2
  have hR : ∀ l, aeval (j ∘ a) (q l) ≠ 0 ∧ aeval (j ∘ a) (q l) * (j ∘ b) l = aeval (j ∘ a) (p l) := fun l => by
    rw [ev, ev]
    exact ⟨(map_ne_zero j).2 (n l), (map_mul j _ _).symm.trans (congrArg j (e l))⟩
  refine ⟨(le_add_self.trans c).trans (core_arithmetic_le_lem_1462 _ _), ?_⟩
  rw [← mvpolyPolyAbsDef_78 b]
  refine (submodule_lt_lem cmp (((le_add_self.trans c).trans coreArithmeticDef_2204).trans (core_arithmetic_le_lem_1462 9 _)) (mvpolyPolySuppDef_90 κ).1 polynomial_rings_prop_lem_664 (z := j ∘ b) ⟨j ∘ a, (mvpolyPolyAbsDef_78 a).ge, hR⟩
    fun w r _ P m => ?_).mono (MatrixLinearNs192 (b := 12) (MatrixLinearNs192 (b := 3) le_rfl))
  obtain ⟨z, r1, r2⟩ := r
  obtain ⟨D, Q, y⟩ := mvpoly_poly_card_le_lem_2 p q P
  have m' : aeval b P = 0 := (mvpolyPolyAbsDef_78 b).le m
  have v : Q ∈ polyIdealPrimeDef ArtinGaloisStruct462 a := (y K a b fun l => ⟨n l, e l⟩).2.symm.trans (by rw [m', mul_zero])
  exact (mul_eq_zero.1 ((y L z w r2).2.trans (r1 v))).resolve_left (y L z w r2).1
theorem matrix_linear_iff_of_submodule_lem_24 (h_step_hyp_17284 : IsIdealSubmodulePrimeExistsPred) (matrixMatrixDef_114 : MatrixLinearNs502) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) (c : card σ + card κ ≤ g) (a : σ → K) (f : κ → σ) (h : ArtinGaloisNs120 g (polyIdealPrimeDef ArtinGaloisStruct462 a)) :
    ArtinGaloisNs120 (U 20 g) (polyIdealPrimeDef ArtinGaloisStruct462 (a ∘ f)) := by
  obtain ⟨L, _, _, cl, _, _, un, -⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 ArtinGaloisStruct462 K
  obtain ⟨e, he⟩ := mvpoly_poly_nat_deg_le_lem (K := L) (T := {P ∈ polyIdealPrimeDef ArtinGaloisStruct462 a | P.totalDegree ≤ g}) fun _ u => u.2
  have h' : polyIdealPrimeDef ArtinGaloisStruct462 a = Ideal.span {P ∈ polyIdealPrimeDef ArtinGaloisStruct462 a | P.totalDegree ≤ g} := h
  rw [← h'] at he
  have cs : card σ ≤ g := le_self_add.trans c
  obtain ⟨N, n, b⟩ : ∃ N, card (σ → Fin (g + 1)) ≤ N ∧ N * N + N + ((g + 1) * (g + 1) + (g + 1)) ≤ U 1 g := by
    have a0 : ∀ j, PolynomialRingsNs1172.Le j (PolynomialRingsNs1172.T 0 (U 0 g)) g := fun _ => PolynomialRingsNs1172.Le.coreArithmeticDef_56 ((core_arithmetic_le_lem_1462 0 g).trans (PolynomialRingsNs1172.core_arithmetic_le_lem_3080 0 _))
    have a1 : PolynomialRingsNs1172.Le 1 (PolynomialRingsNs1172.T 0 (U 0 g)) (g + 1) := (a0 0).add (PolynomialRingsNs1172.Le.core_arithmetic_eq_lem_126 (by omega))
    have a3 : PolynomialRingsNs1172.Le 3 (PolynomialRingsNs1172.T 0 (U 0 g)) ((g + 1) ^ g) := a1.pow (a0 1)
    exact ⟨(g + 1) ^ g, by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_le_pow_right g.succ_pos cs,
      core_arithmetic_le_lem_5758 0 6 (((a3.mul a3).add (a3.mono (by omega))).add (((a1.mul a1).add (a1.mono (by omega))).mono (by omega)))⟩
  have nn := Nat.mul_le_mul n n
  have sq : card σ * g + 1 ≤ (g + 1) * (g + 1) := by nlinarith [Nat.mul_le_mul_right g cs]
  have g2 : U 1 g ≤ U 2 g := core_arithmetic_le_lem_1444 (by omega) le_rfl
  have finrank_eq_lem_10 := core_arithmetic_le_lem_1462 9 (U 2 g)
  have cc : card (((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) + card (σ → Fin (g + 1)) + 2 ≤ U 1 g := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]; omega
  have polynomial_rings_prop_lem_664 := proj (K := L) (κ := (σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) (σ := σ) (g := U 2 g) matrixMatrixDef_114 (by rw [Fintype.card_sum] at cc; omega)
    (fun v z => (∀ i, ∑ m, v (.inl (i, m)) * ∏ s, z s ^ (m s : ℕ) = 0) ∧ ∀ l, v (.inr l) = z (f l)) fun v z v' z' s r => by
    refine ⟨fun i => ?_, fun l => (abelian_heights_lt_lem_46 (k := ArtinGaloisStruct462) (Sum.elim v' z') (.inl (.inr l)) (.inr (f l))).1 ((s _ ((IsCoreArithmeticEqPred2 matrix_linear_eq_of_mvpoly_poly_lem_274 (g := U 1 g) (by omega) (mvpoly_poly_eq_lem_2430 (by omega) _)
      (mvpoly_poly_le_of_deg_lem (by omega) (artin_galois_le_lem_1626 (q := -1) (by omega)) (by rw [Finsupp.degree_single]; omega))).1.mono (MatrixLinearNs192 (b := 1) le_rfl))).1
        ((abelian_heights_lt_lem_46 (k := ArtinGaloisStruct462) (Sum.elim v z) (.inl (.inr l)) (.inr (f l))).2 (r.2 l)))⟩
    have t : ∀ m : σ → Fin (g + 1), PolynomialRingsNs8 (U 1 g) (X (.inl (.inl (i, m))) * ∏ s, X (.inr s) ^ (m s : ℕ) :
        MvPolynomial (((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) ArtinGaloisStruct462) := fun m => by
      obtain ⟨u, y, d⟩ := term (k := ArtinGaloisStruct462) (Sum.inl (Sum.inl (i, m)) : ((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) Sum.inr m
      rw [y]
      exact mvpoly_poly_le_of_deg_lem (by omega) (deg_le_lem_48 (by omega)) (by omega)
    have := s _ (((matrix_linear_eq_of_mvpoly_poly_lem_274 ArtinGaloisStruct462 _ (σ → Fin (g + 1)) (U 1 g) (le_self_add.trans cc)).2.1 _ t).1.mono (MatrixLinearNs192 (b := 1) le_rfl))
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr] at this
    exact this.1 (r.1 i)
  have w := (((h_step_hyp_17284 L κ ((σ → Fin (g + 1)) × (σ → Fin (g + 1))) (U 9 (U 2 g)) (by rw [Fintype.card_prod]; omega) cl).1 _
    (fun im => algebraMap ArtinGaloisStruct462 L (e im.1 im.2)) un polynomial_rings_prop_lem_664).2 _ (Set.mem_insert _ _)).1
  have : (polyIdealPrimeDef ArtinGaloisStruct462 a).IsPrime := RingHom.ker_isPrime _
  obtain ⟨T, t1, t2⟩ := ideal_prime_eq_zero_lem (polyIdealPrimeDef ArtinGaloisStruct462 a) f (by exact fun x => exists_congr fun z => and_congr_left' (he z)) w fun _ u => u.2
  exact (ArtinGaloisNs120.convexMeasureDef_16 ((Ideal.ext fun P => show aeval (a ∘ f) P = 0 ↔ aeval a (rename f P) = 0 by rw [aeval_rename]).trans t1) t2).mono
    (MatrixLinearNs192 (b := 11) (MatrixLinearNs192 (b := 2) le_rfl))
end ArtinGaloisNs704
open ArtinGaloisNs704
theorem artin_galois_le_lem_2274 (cmp : IsMatrixLinearEqPred1446) (h_step_hyp_17284 : IsIdealSubmodulePrimeExistsPred) (matrixMatrixDef_114 : MatrixLinearNs502) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) : IsMvpolyPolyIdealExistsPred58 := fun K σ κ _ _ _ _ g c => by
  have cs : card σ ≤ g := le_self_add.trans c
  refine ⟨IsAbsExistsPred156 cmp matrixMatrixDef_114 matrix_linear_mem_of_mvpoly_poly_lem_134 matrix_linear_eq_of_mvpoly_poly_lem_274 c, fun I h p m => ?_, fun p hp => ⟨?_, ?_⟩, matrix_linear_iff_of_submodule_lem_24 h_step_hyp_17284 matrixMatrixDef_114 matrix_linear_mem_of_mvpoly_poly_lem_134 matrix_linear_eq_of_mvpoly_poly_lem_274 c, fun a t h u =>
    ⟨by rw [Fintype.card_option]; omega, ArtinGaloisNs164.convexMeasureDef_16 (s := rename some '' {P ∈ polyIdealPrimeDef ArtinGaloisStruct462 a | PolynomialRingsNs8 g P})
      ((opt u).trans ((congrArg (Ideal.map (rename some)) h.2).trans (Ideal.map_span _ _)))
      (Set.forall_mem_image.2 fun P v => (v.2.mono g.le_succ).core_arithmetic_eq_lem_22754 g.succ_pos (Option.some_injective σ))⟩⟩
  · obtain ⟨L, _, _, _, _, _, -, mvpolyPolySuppDef_90⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 ArtinGaloisStruct462 K
    obtain ⟨z, rfl⟩ := (mvpolyPolySuppDef_90 σ).1 p m.1.1
    exact (submodule_lt_lem cmp cs (mvpolyPolySuppDef_90 σ).1 h.polynomial_rings_prop_lem_664 m.1.2 fun z' u l => m.2 ⟨RingHom.ker_isPrime _, u⟩ l).mono (core_arithmetic_le_lem_1444 (by omega) le_rfl)
  · obtain ⟨P, a, b, d⟩ := all matrix_linear_eq_of_mvpoly_poly_lem_274 cs p.primeCompl
    exact ⟨P, a, b, fun Q n => d Q n fun e => n (e ▸ p.zero_mem)⟩
  · obtain ⟨P, a, b, d⟩ := all matrix_linear_eq_of_mvpoly_poly_lem_274 cs
      { carrier := {P | P ∉ p ∧ ∃ e, P.IsHomogeneous e}
        mul_mem' := fun ⟨a, _, b⟩ ⟨c, _, d⟩ => ⟨hp.mul_notMem a c, _, b.mul d⟩
        one_mem' := ⟨(Ideal.ne_top_iff_one p).1 hp.ne_top, 0, isHomogeneous_one _ _⟩ }
    exact ⟨P, a.1, b, a.2, fun Q n u v => d Q ⟨n, v⟩ (fun e => n (e ▸ p.zero_mem)) u⟩
end MatrixLinearNs2212.K
