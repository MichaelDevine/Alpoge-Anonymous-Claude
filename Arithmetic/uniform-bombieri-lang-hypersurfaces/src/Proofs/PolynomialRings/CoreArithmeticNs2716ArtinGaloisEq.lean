import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.MatrixLinearNs2212ArtinGalois1038
import Proofs.PolynomialRings.PolynomialRingsNs1070PolynomialRingsLe
import Proofs.MatrixLinear.MatrixLinearNs2648MvpolyPolySubmodule
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.K.PolynomialRingsNs1070.CoreArithmeticNs2716
open MvPolynomial Matrix Set Function
open scoped Classical
abbrev IsArtinGaloisEqPred1512 (F : Type) [Field F] {α : Type} [MatrixLinearNs44 F α] (R : ℕ) (S : α → Prop) : Prop := IsArtinGaloisEqPred256 (MatrixLinearNs2212.artinGaloisDef_1038 F) R fun _ => S
variable {F : Type} [Field F] {α β σ ι : Type} [MatrixLinearNs44 F α] [MatrixLinearNs44 F β] {R R' d : ℕ} {S S' : α → Prop}
theorem polynomial_rings_le_lem_1476 {z : F} (l : R ≤ R') (h : PolynomialRingsNs410 R z) : PolynomialRingsNs410 R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem poly_card_coeff_le_lem_4 {n : ℕ} (l : n ≤ R) (p : 1 ≤ R) : PolynomialRingsNs410 R (n : F) := by
  refine ⟨Polynomial.X - Polynomial.C (n : ℤ), Polynomial.X_sub_C_ne_zero (n : ℤ), by rwa [Polynomial.natDegree_X_sub_C], fun i => ?_, by simp⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, abs_le]
  split_ifs <;> omega
theorem mvpoly_poly_card_le_lem_42 {κ : Type} [Fintype κ] (m : κ → ι →₀ ℕ) (c : Fintype.card κ ≤ R) (p : 1 ≤ R) (t : ∀ μ, (m μ).sum (fun _ e => e) ≤ R) :
    PolynomialRingsNs8 R (∑ μ, monomial (m μ) (1 : F)) := ⟨totalDegree_finsetSum_le fun μ _ => (totalDegree_monomial_le _ _).trans (t μ), fun n => by
  simp only [coeff_sum, coeff_monomial, Finset.sum_boole]
  exact poly_card_coeff_le_lem_4 ((Finset.card_filter_le _ _).trans c) p⟩
theorem mvpoly_poly_eq_lem_2430 (p : 1 ≤ R) (i : ι) : PolynomialRingsNs8 R (X i : MvPolynomial ι F) := by
  simpa [X] using mvpoly_poly_card_le_lem_42 (fun _ : Unit => Finsupp.single i 1) p p fun _ => by simpa
theorem mvpoly_poly_le_lem_228 (p : 1 ≤ R) : PolynomialRingsNs8 R (0 : MvPolynomial ι F) := by simpa using mvpoly_poly_card_le_lem_42 (ι := ι) Empty.elim (Nat.zero_le R) p nofun
theorem mvpoly_poly_le_lem_286 (p : 1 ≤ R) : PolynomialRingsNs8 R (1 : MvPolynomial ι F) := by simpa using mvpoly_poly_card_le_lem_42 (fun _ : Unit => (0 : ι →₀ ℕ)) p p fun _ => by simp
theorem polynomial_rings_eq_lem_5348 (l : R ≤ R') (h : IsArtinGaloisEqPred1512 F R S) : IsArtinGaloisEqPred1512 F R' S := fun w a w' a' e => h w a w' a' fun P Q p q =>
  e P Q ⟨p.1.trans l, fun m => polynomial_rings_le_lem_1476 l (p.2 m)⟩ ⟨q.1.trans l, fun m => polynomial_rings_le_lem_1476 l (q.2 m)⟩
theorem polynomial_rings_eq_lem_754 (h : IsArtinGaloisEqPred1512 F R S) (h' : IsArtinGaloisEqPred1512 F R S') : IsArtinGaloisEqPred1512 F R fun a => S a → S' a := fun w a w' a' e u v =>
  h' w a w' a' e (u (h w' a' w a (fun P Q p q => (e P Q p q).symm) v))
theorem polynomial_rings_eq_lem_7332 (h : IsArtinGaloisEqPred1512 F R S) (h' : IsArtinGaloisEqPred1512 F R S') : IsArtinGaloisEqPred1512 F R fun a => S a ∧ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem polynomial_rings_eq_lem_2346 (h : IsArtinGaloisEqPred1512 F R S) (h' : IsArtinGaloisEqPred1512 F R S') : IsArtinGaloisEqPred1512 F R fun a => S a ∨ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem polynomial_rings_eq_lem_4542 {ι : Sort _} {S : ι → α → Prop} (h : ∀ i, IsArtinGaloisEqPred1512 F R (S i)) : IsArtinGaloisEqPred1512 F R fun a => ∀ i, S i a := fun w a w' a' e u i => h i w a w' a' e (u i)
theorem inj_le_lem_16 {P Q} (p : PolynomialRingsNs8 R P) (q : PolynomialRingsNs8 R Q) {f g : α → F} (a : ∀ x, ev x P = f x) (b : ∀ x, ev x Q = g x) : IsArtinGaloisEqPred1512 F R fun x => f x = g x :=
  fun _ x _ x' e u => (a x').symm.trans (((e P Q p q).1 ((a x).trans (u.trans (b x).symm))).trans (b x'))
theorem polynomial_rings_eq_of_inj_lem_30 (p : 1 ≤ R) (h : IsArtinGaloisEqPred1512 F R S) (f : β → α) {j : MatrixLinearNs44.ι F α → MatrixLinearNs44.ι F β} (i : Injective j) (c : ∀ b, MatrixLinearNs44.e b ∘ j = MatrixLinearNs44.e (f b)) :
    IsArtinGaloisEqPred1512 F R fun b => S (f b) := fun w b w' b' e => h w _ w' _ fun P Q u v => by
  have r : ∀ P, PolynomialRingsNs8 R P → PolynomialRingsNs8 R (rename j P : MvPolynomial _ F) := fun P u => ⟨(totalDegree_rename_le _ _).trans u.1, fun m => by
    by_cases z : (rename j P).coeff m = 0
    · exact z ▸ (mvpoly_poly_le_lem_228 p).2 m
    obtain ⟨n, rfl, -⟩ := coeff_rename_ne_zero j P m z
    exact (coeff_rename_mapDomain j i P n).symm ▸ u.2 n⟩
  simpa only [ev, eval_rename, c] using e _ _ (r P u) (r Q v)
theorem polynomial_rings_exists_lem_740 (matrixMatrixDef_114 : MatrixLinearNs502 (MatrixLinearNs2212.artinGaloisDef_1038 F)) (b : ContainsSpecialLinear R) (p : diff_deriv_eq_lem F α ≤ R) (q : diff_deriv_eq_lem F β ≤ R) {S : α × β → Prop} (h : IsArtinGaloisEqPred1512 F R S) :
    IsArtinGaloisEqPred1512 F (A 1 R) fun a => ∃ b, S (a, b) := fun w a w' a' e ⟨x, u⟩ => (matrixMatrixDef_114 α β R b p q w a w' a' e x).imp fun _ v => h _ _ _ _ v u
theorem polynomial_rings_eq_lem_5554 (matrixMatrixDef_114 : MatrixLinearNs502 (MatrixLinearNs2212.artinGaloisDef_1038 F)) (b : ContainsSpecialLinear R) (p : diff_deriv_eq_lem F α ≤ R) (q : diff_deriv_eq_lem F β ≤ R) {S : α × β → Prop} (h : IsArtinGaloisEqPred1512 F R S) :
    IsArtinGaloisEqPred1512 F (A 1 R) fun a => ∀ b, S (a, b) := fun w a w' a' e u x => (matrixMatrixDef_114 α β R b p q w' a' w a (fun P Q p q => (e P Q p q).symm) x).elim
  fun y v => h _ _ _ _ (fun P Q p q => (v P Q p q).symm) (u y)
theorem card_eq_lem_148 : diff_deriv_eq_lem F (α × β) = diff_deriv_eq_lem F α + diff_deriv_eq_lem F β := Fintype.card_sum
theorem card_le_lem_540 [Fintype σ] : diff_deriv_eq_lem F (σ → F) = Fintype.card σ := (Fintype.card_prod σ Unit).trans (mul_one _)
variable [Fintype σ]
theorem polynomial_rings_eq_lem_3284 (p : 1 ≤ R) (j : σ) {Q} (q : PolynomialRingsNs8 R Q) {g : α × (σ → F) → F} (b : ∀ x, ev x Q = g x) : IsArtinGaloisEqPred1512 F R fun t => t.2 j = g t :=
  inj_le_lem_16 (α := α × (σ → F)) (P := (X (Sum.inr (j, ())) : MvPolynomial (MatrixLinearNs44.ι F α ⊕ σ × Unit) F)) (mvpoly_poly_eq_lem_2430 p _) q (fun _ => by exact eval_X _) b
theorem polynomial_rings_eq_lem_1762 (p : 1 ≤ R) (j : σ) : IsArtinGaloisEqPred1512 F R fun t : (α × (σ → F)) × (σ → F) => t.2 j = t.1.2 j :=
  polynomial_rings_eq_lem_3284 (α := α × (σ → F)) p j (Q := (X (Sum.inl (Sum.inr (j, ()))) : MvPolynomial ((MatrixLinearNs44.ι F α ⊕ σ × Unit) ⊕ σ × Unit) F)) (mvpoly_poly_eq_lem_2430 p _)
    fun _ => by exact eval_X _
theorem polynomial_rings_eq_zero_of_card_lem (c : Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) :
    IsArtinGaloisEqPred1512 F R fun u : ((σ → Fin (d + 1)) → F) × (σ → F) => aeval u.2 (matrix_linear_eq_of_mvpoly_poly_lem_274 d u.1) = 0 :=
  inj_le_lem_16 (mvpoly_poly_card_le_lem_42 (ι := ((σ → Fin (d + 1)) × Unit) ⊕ σ × Unit) (fun μ => .single (.inl (μ, ())) 1 + (ex μ).mapDomain fun i => .inr (i, ())) c
    (le_of_add_le_left t) fun μ => by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
      exact (add_le_add le_rfl (combinatorics_graph_le_lem_722 μ)).trans t) (mvpoly_poly_le_lem_228 (le_of_add_le_left t)) (fun x => (map_sum _ _ _).trans ((Finset.sum_congr rfl
        fun μ _ => by
          rw [eval_monomial, map_smul, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _,
            map_one, one_mul, one_mul]
          exact congrArg₂ (· * ·) ((Finsupp.prod_single_index (by exact pow_zero _)).trans (pow_one _))
            (Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _)).trans (map_sum (aeval x.2) _ _).symm)) fun _ => map_zero _
theorem small [IsAlgClosed F] (matrixMatrixDef_114 : MatrixLinearNs502 (MatrixLinearNs2212.artinGaloisDef_1038 F)) (wt : IsNcardAbsExistsPred22 (MatrixLinearNs2212.artinGaloisDef_1038 F)) (b : ContainsSpecialLinear R) {S : α × (σ → F) → Prop} (h : IsArtinGaloisEqPred1512 F R S) (s : Fintype.card σ ≤ R)
    (c : diff_deriv_eq_lem F α + Fintype.card (σ → Fin (d + 1)) + Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) {a : α}
    (g : (σ → Fin (d + 1)) → F) {i Z v} {U : Set ((σ → Fin (d + 1)) → F)}
    (e : ∀ v, matrix_linear_eq_of_mvpoly_poly_lem_274 d g * matrix_linear_eq_of_mvpoly_poly_lem_274 d v ∈ vanishingIdeal F {x | S (a, x)} ↔ v ∈ U) (u : MatrixLinearNs2678 U i Z v ∧ ∀ c', MatrixLinearNs2678 U i Z c' → c' = v) :
    ArtinGaloisNs2632 F (A 5 R) a v := by
  have p := le_of_add_le_left t
  have z := polynomial_rings_eq_zero_of_card_lem (F := F) (le_of_add_le_right c) t
  have c1 : diff_deriv_eq_lem F ((σ → Fin (d + 1)) → F) ≤ R := card_le_lem_540.trans_le (le_of_add_le_right c)
  have c2 : diff_deriv_eq_lem F (α × ((σ → Fin (d + 1)) → F)) ≤ R := by rw [card_eq_lem_148, card_le_lem_540]; exact le_of_add_le_left c
  have matrix_linear_eq_lem_12938 : diff_deriv_eq_lem F ((α × ((σ → Fin (d + 1)) → F)) × ((σ → Fin (d + 1)) → F)) ≤ R := by rwa [card_eq_lem_148, card_eq_lem_148, card_le_lem_540]
  have l := fun j {x} (h : x ≤ R) => h.trans (matrix_linear_le_lem_576 j R)
  have h1 : IsArtinGaloisEqPred1512 F (A 1 R) fun t : (α × _) × _ => MatrixLinearNs2678 {v | matrix_linear_eq_of_mvpoly_poly_lem_274 d t.1.2 * matrix_linear_eq_of_mvpoly_poly_lem_274 d v ∈ vanishingIdeal F {x | S (t.1.1, x)}} i Z t.2 := by
    simp only [MatrixLinearNs2678, mem_setOf, mem_vanishingIdeal_iff, map_mul, mul_eq_zero]
    exact polynomial_rings_eq_lem_7332 (polynomial_rings_eq_lem_5554 matrixMatrixDef_114 b matrix_linear_eq_lem_12938 (card_le_lem_540.trans_le s) (polynomial_rings_eq_lem_754 (polynomial_rings_eq_of_inj_lem_30 p h (fun t => (t.1.1.1, t.2)) ((Sum.inl_injective.comp
      Sum.inl_injective).sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (polynomial_rings_eq_lem_2346 (polynomial_rings_eq_of_inj_lem_30 p z (fun t => (t.1.1.2, t.2))
        ((Sum.inl_injective.comp Sum.inr_injective).sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (polynomial_rings_eq_of_inj_lem_30 p z
          (fun t => (t.1.2, t.2)) (Sum.inr_injective.sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)))))
      (polynomial_rings_eq_lem_7332 (polynomial_rings_eq_lem_3284 (l 1 p) i (mvpoly_poly_le_lem_286 (l 1 p)) fun _ => map_one _) (polynomial_rings_eq_lem_4542 fun j => polynomial_rings_eq_lem_4542 fun _ =>
        polynomial_rings_eq_lem_3284 (l 1 p) j (mvpoly_poly_le_lem_228 (l 1 p)) fun _ => map_zero _))
  have h2 := polynomial_rings_eq_lem_7332 (polynomial_rings_eq_lem_5348 (matrix_linear_le_lem_576 1 _) h1) (polynomial_rings_eq_lem_5554 matrixMatrixDef_114 (l 1 b) (l 1 matrix_linear_eq_lem_12938) (l 1 c1) (polynomial_rings_eq_lem_754 (polynomial_rings_eq_of_inj_lem_30 (l 1 p) h1 (fun t : (_ × _) × _ => (t.1.1, t.2))
    (Sum.inl_injective.sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (polynomial_rings_eq_lem_4542 (polynomial_rings_eq_lem_1762 (l 1 p)))))
  rw [inj_eq_lem_186] at h2
  have h3 := polynomial_rings_exists_lem_740 matrixMatrixDef_114 (l 2 b) (l 2 c2) (l 2 c1) (polynomial_rings_eq_of_inj_lem_30 (l 2 p) h2 (fun t : (_ × _) × _ => ((t.1.1, t.2), t.1.2)) inj_abs_le_lem_8 fun _ =>
    funext (by rintro ((_ | _) | _) <;> rfl))
  rw [inj_eq_lem_186] at h3
  have c0 : diff_deriv_eq_lem F α ≤ R := le_of_add_le_left (le_of_add_le_left c)
  obtain rfl : {v | matrix_linear_eq_of_mvpoly_poly_lem_274 d g * matrix_linear_eq_of_mvpoly_poly_lem_274 d v ∈ vanishingIdeal F {x | S (a, x)}} = U := Set.ext e
  have r := ((wt _ _ _ (l 3 b) (l 3 c0) (l 3 c1) _ h3 () a v ⟨g, u.1, fun c' w => congrFun (u.2 c' w)⟩).2
    (((Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal F {x | S (a, x)})).finite_subsets.countable.biUnion
      (t := fun 𝒮 _ => {v | MatrixLinearNs2678 {v | matrix_linear_eq_of_mvpoly_poly_lem_274 d v ∈ sInf 𝒮} i Z v ∧ ∀ c', MatrixLinearNs2678 {v | matrix_linear_eq_of_mvpoly_poly_lem_274 d v ∈ sInf 𝒮} i Z c' → ∀ j, c' j = v j}) fun _ _ =>
        Set.Subsingleton.countable fun x p y q => funext (q.2 x p.1)).mono fun v ⟨g, w⟩ => mem_biUnion (sep_subset _ (matrix_linear_eq_of_mvpoly_poly_lem_274 d g ∉ ·)) (by
          simp only [suppSumDef] at w; exact w))).1
  rw [inj_eq_lem_186] at r
  exact r
def ArtinGaloisNs912 (R : ℕ) (x : F) : Prop := ∃ P : MvPolynomial (MatrixLinearNs44.ι F (Unit × F)) F, PolynomialRingsNs8 R P ∧ ev ((), x) P = 0 ∧ ∃ t : F, ev ((), t) P ≠ 0
theorem matrix_linear_prop_of_matrix_lem [IsAlgClosed F] [CharZero F] (b : ContainsSpecialLinear R) (s : Fintype.card σ ≤ R) {S : Set (σ → F)} {𝓕 : Finset (MvPolynomial σ F)}
    (p1 : ∀ x ∈ S, ∀ x', (∀ f ∈ 𝓕, aeval x f = 0 ↔ aeval x' f = 0) → x' ∈ S) (p2 : ∀ f ∈ 𝓕, f.totalDegree ≤ R) (core_arithmetic_ne_zero_lem_70 : 𝓕.card ≤ R) :
    (vanishingIdeal F S).minimalPrimes.ncard ≤ A 4 R ∧ ∀ q ∈ insert (vanishingIdeal F S) (vanishingIdeal F S).minimalPrimes, q = CoreArithmeticNs3500 q (A 4 R) ∧
      (MatrixLinearNs502 (MatrixLinearNs2212.artinGaloisDef_1038 F) → IsNcardAbsExistsPred22 (MatrixLinearNs2212.artinGaloisDef_1038 F) → IsArtinGaloisEqPred1512 F R (fun t : Unit × (σ → F) => t.2 ∈ S) →
        q ≤ Ideal.span {f ∈ q | f.totalDegree ≤ A 8 R ∧ ∀ m, f.coeff m = 0 ∨ ArtinGaloisNs912 (A 8 R) (f.coeff m)}) := by
  have K : ∀ x, R ≤ x → ConvexMeasureNs32 F x (ack 6 x) := fun x l σ μ ν _ _ M p q r => (PureShimuraBounds.MatrixLinearNs2648.core_arithmetic_eq_lem_19180 F σ μ ν x M (b.trans l) p q r).1
  have c : diff_deriv_eq_lem F Unit ≤ R := (Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R)
  unfold ContainsSpecialLinear at b
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ack 6 (E 5 R) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ack 6 (E 8 Y) := ⟨_, rfl⟩
  have sumDef_200 : E 5 R ≤ Y := hY ▸ (lt_ack_right 6 _).le
  have core_arithmetic_le_lem_1694 : R ≤ Y := (convexMeasureDef_642 le_rfl).trans sumDef_200
  have matrix_linear_eq_lem_4104 : E 8 Y ≤ B := hB ▸ (lt_ack_right 6 _).le
  have mvpoly_poly_eq_lem_1986 : R ≤ B := core_arithmetic_le_lem_1694.trans ((convexMeasureDef_642 le_rfl).trans matrix_linear_eq_lem_4104)
  have e1 : E 2 R ≤ Y := (matrix_linear_le_lem_2308 le_rfl 3).trans sumDef_200
  have d1 : Y + E 2 R ≤ E 1 Y := core_arithmetic_eq_lem_22556 (j := 0) le_rfl e1
  obtain ⟨n, q⟩ := mvpoly_poly_exists_of_ideal_prime_lem (S := S) (𝓕 := 𝓕) (d := R) (e := E 2 R) (N := E 6 Y) p1 p2 (by omega) (hY ▸ K (E 5 R) (convexMeasureDef_642 le_rfl)) (hB ▸ K (E 8 Y) (convexMeasureDef_642 core_arithmetic_le_lem_1694))
    (matrix_linear_le_lem_824 (convexMeasureDef_642 le_rfl) (matrix_linear_le_lem_824 (j := 0) (convexMeasureDef_642 (by omega)) s)) (matrix_linear_le_lem_46 (matrix_linear_le_lem_824 (convexMeasureDef_642 (by omega)) (convexMeasureDef_642 (core_arithmetic_ne_zero_lem_70.trans core_arithmetic_le_lem_1694))) (convexMeasureDef_642 e1)) (convexMeasureDef_642 s) (matrix_linear_le_lem_46 (matrix_linear_le_lem_2308 le_rfl 2) (core_arithmetic_eq_lem_22556 (core_arithmetic_eq_lem_22556 le_rfl le_rfl) (matrix_linear_le_lem_2308 le_rfl 1)))
    (convexMeasureDef_642 (s.trans core_arithmetic_le_lem_1694)) (matrix_linear_le_lem_2308 (matrix_linear_le_lem_46 (convexMeasureDef_642 (s.trans core_arithmetic_le_lem_1694)) d1) 6) (core_arithmetic_eq_lem_22556 (matrix_linear_le_lem_46 le_rfl (matrix_linear_le_lem_2308 (matrix_linear_le_lem_824 (core_arithmetic_eq_lem_22556 d1 (convexMeasureDef_642 (by omega))) (convexMeasureDef_642 (s.trans core_arithmetic_le_lem_1694))) 3))
      (convexMeasureDef_642 (by omega))) ((matrix_linear_le_lem_2308 d1 7).trans matrix_linear_eq_lem_4104) ((matrix_linear_le_lem_2308 (matrix_linear_le_lem_46 le_rfl (matrix_linear_le_lem_2308 d1 5)) 1).trans matrix_linear_eq_lem_4104)
  have t : E 4 B ≤ A 3 R := hB ▸ (abs_le_lem_1644 4 _).trans (ack_mono_right 6 ((core_arithmetic_eq_lem_22556 le_rfl (convexMeasureDef_642 (by omega))).trans (hY ▸ (abs_le_lem_1644 9 _).trans
    (ack_mono_right 6 ((core_arithmetic_eq_lem_22556 le_rfl (convexMeasureDef_642 (by omega))).trans (submodule_le_lem_128 (by omega)))))))
  have matrix_linear_lt_lem_352 : B ≤ A 4 R := ((convexMeasureDef_642 le_rfl).trans t).trans (inj_eq_lem_186 1 3 R ▸ matrix_linear_le_lem_576 1 _)
  refine ⟨n.trans (((matrix_linear_le_lem_2308 le_rfl 2).trans matrix_linear_eq_lem_4104).trans matrix_linear_lt_lem_352), fun p u => ⟨((q p u).1.trans_le (mvpoly_poly_ideal_le_lem_22 le_rfl matrix_linear_lt_lem_352)).antisymm abelian_heights_eq_lem_6, fun matrixMatrixDef_114 wt h =>
    (matrix_linear_le_of_mvpoly_poly_lem_36 (q p u).1 (matrixDef_12 _)).trans (Ideal.span_mono ?_)⟩⟩
  rintro _ ⟨v, ⟨i, Z, w⟩, rfl⟩
  obtain ⟨g, g1, g2⟩ := (q p u).2
  have k : Fintype.card (σ → Fin (B + 1)) ≤ E 2 B := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact matrix_linear_le_lem_824 (core_arithmetic_eq_lem_22556 (j := 0) le_rfl (convexMeasureDef_642 (by omega))) (convexMeasureDef_642 (s.trans mvpoly_poly_eq_lem_1986))
  have m := (matrix_linear_le_lem_2308 (core_arithmetic_eq_lem_22556 (convexMeasureDef_642 (show 1 ≤ B by omega)) (matrix_linear_le_lem_46 (j := 0) (s.trans mvpoly_poly_eq_lem_1986) le_rfl)) 2).trans t
  have := small matrixMatrixDef_114 wt (b.trans (matrix_linear_le_lem_576 3 R)) (polynomial_rings_eq_lem_5348 (matrix_linear_le_lem_576 3 R) h) (s.trans (matrix_linear_le_lem_576 3 R)) ((core_arithmetic_eq_lem_22556 (core_arithmetic_eq_lem_22556 (convexMeasureDef_642 (c.trans mvpoly_poly_eq_lem_1986)) k) (matrix_linear_le_lem_2308 k 1)).trans t) m
    (a := ()) _ (fun v => by rw [mvpoly_poly_le_of_tot_deg_lem_2 g1]; exact g2 _) w
  rw [inj_eq_lem_186] at this
  replace m := m.trans (inj_eq_lem_186 5 3 R ▸ matrix_linear_le_lem_576 5 _)
  exact ⟨w.1.1, (mvpoly_poly_ideal_le_lem_2 v).trans (le_of_add_le_right m), fun n => (coeff_tot_deg_exists_lem v n).elim (fun ⟨μ, e⟩ => .inr (e ▸ (coeff_exists_lem_86 v μ).symm ▸ this (μ, ())))
    fun z => .inl z.2⟩

end PureShimuraBounds.K.PolynomialRingsNs1070.CoreArithmeticNs2716
