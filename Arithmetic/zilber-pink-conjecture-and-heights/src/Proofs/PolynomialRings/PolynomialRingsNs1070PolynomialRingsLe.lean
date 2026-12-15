import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.MatrixLinear.PolynomialRingsNs1070InjLe38

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.K.PolynomialRingsNs1070
open MvPolynomial Matrix Set Function
open scoped Classical
variable {α β σ ι : Type} [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℂ β] {R R' d : ℕ} {S S' : α → Prop}

theorem polynomial_rings_le_lem_1476 {z : ℂ} (l : R ≤ R') (h : PolynomialRingsNs410 R z) : PolynomialRingsNs410 R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem poly_card_coeff_le_lem_4 {n : ℕ} (l : n ≤ R) (p : 1 ≤ R) : PolynomialRingsNs410 R (n : ℂ) := by
  refine ⟨Polynomial.X - Polynomial.C (n : ℤ), Polynomial.X_sub_C_ne_zero (n : ℤ), by rwa [Polynomial.natDegree_X_sub_C], fun i => ?_, by simp⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, abs_le]
  split_ifs <;> omega
theorem mvpoly_poly_card_le_lem_42 {κ : Type} [Fintype κ] (m : κ → ι →₀ ℕ) (c : Fintype.card κ ≤ R) (p : 1 ≤ R) (t : ∀ μ, (m μ).sum (fun _ e => e) ≤ R) :
    PolynomialRingsNs8 R (∑ μ, monomial (m μ) (1 : ℂ)) := ⟨totalDegree_finsetSum_le fun μ _ => (totalDegree_monomial_le _ _).trans (t μ), fun n => by
  simp only [coeff_sum, coeff_monomial, Finset.sum_boole]
  exact poly_card_coeff_le_lem_4 ((Finset.card_filter_le _ _).trans c) p⟩
theorem mvpoly_poly_eq_lem_2430 (p : 1 ≤ R) (i : ι) : PolynomialRingsNs8 R (X i : MvPolynomial ι ℂ) := by
  simpa [X] using mvpoly_poly_card_le_lem_42 (fun _ : Unit => Finsupp.single i 1) p p fun _ => by simpa
theorem mvpoly_poly_le_lem_228 (p : 1 ≤ R) : PolynomialRingsNs8 R (0 : MvPolynomial ι ℂ) := by simpa using mvpoly_poly_card_le_lem_42 (ι := ι) Empty.elim (Nat.zero_le R) p nofun
theorem mvpoly_poly_le_lem_286 (p : 1 ≤ R) : PolynomialRingsNs8 R (1 : MvPolynomial ι ℂ) := by simpa using mvpoly_poly_card_le_lem_42 (fun _ : Unit => (0 : ι →₀ ℕ)) p p fun _ => by simp
theorem polynomial_rings_eq_lem_5348 (l : R ≤ R') (h : IsArtinGaloisEqPred1512 R S) : IsArtinGaloisEqPred1512 R' S := fun w a w' a' e => h w a w' a' fun P Q p q =>
  e P Q ⟨p.1.trans l, fun m => polynomial_rings_le_lem_1476 l (p.2 m)⟩ ⟨q.1.trans l, fun m => polynomial_rings_le_lem_1476 l (q.2 m)⟩
theorem polynomial_rings_eq_lem_754 (h : IsArtinGaloisEqPred1512 R S) (h' : IsArtinGaloisEqPred1512 R S') : IsArtinGaloisEqPred1512 R fun a => S a → S' a := fun w a w' a' e u v =>
  h' w a w' a' e (u (h w' a' w a (fun P Q p q => (e P Q p q).symm) v))
theorem polynomial_rings_eq_lem_7332 (h : IsArtinGaloisEqPred1512 R S) (h' : IsArtinGaloisEqPred1512 R S') : IsArtinGaloisEqPred1512 R fun a => S a ∧ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem polynomial_rings_eq_lem_2346 (h : IsArtinGaloisEqPred1512 R S) (h' : IsArtinGaloisEqPred1512 R S') : IsArtinGaloisEqPred1512 R fun a => S a ∨ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem polynomial_rings_eq_lem_4542 {ι : Sort _} {S : ι → α → Prop} (h : ∀ i, IsArtinGaloisEqPred1512 R (S i)) : IsArtinGaloisEqPred1512 R fun a => ∀ i, S i a := fun w a w' a' e u i => h i w a w' a' e (u i)
theorem inj_le_lem_16 {P Q} (p : PolynomialRingsNs8 R P) (q : PolynomialRingsNs8 R Q) {f g : α → ℂ} (a : ∀ x, ev x P = f x) (b : ∀ x, ev x Q = g x) : IsArtinGaloisEqPred1512 R fun x => f x = g x :=
  fun _ x _ x' e u => (a x').symm.trans (((e P Q p q).1 ((a x).trans (u.trans (b x).symm))).trans (b x'))
theorem polynomial_rings_eq_of_inj_lem_30 (p : 1 ≤ R) (h : IsArtinGaloisEqPred1512 R S) (f : β → α) {j : MatrixLinearNs44.ι ℂ α → MatrixLinearNs44.ι ℂ β} (i : Injective j) (c : ∀ b, MatrixLinearNs44.e b ∘ j = MatrixLinearNs44.e (f b)) :
    IsArtinGaloisEqPred1512 R fun b => S (f b) := fun w b w' b' e => h w _ w' _ fun P Q u v => by
  have r : ∀ P, PolynomialRingsNs8 R P → PolynomialRingsNs8 R (rename j P : MvPolynomial _ ℂ) := fun P u => ⟨(totalDegree_rename_le _ _).trans u.1, fun m => by
    by_cases z : (rename j P).coeff m = 0
    · exact z ▸ (mvpoly_poly_le_lem_228 p).2 m
    obtain ⟨n, rfl, -⟩ := coeff_rename_ne_zero j P m z
    exact (coeff_rename_mapDomain j i P n).symm ▸ u.2 n⟩
  simpa only [ev, eval_rename, c] using e _ _ (r P u) (r Q v)
theorem polynomial_rings_exists_lem_740 (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) (b : ContainsSpecialLinear R) (p : diff_deriv_eq_lem ℂ α ≤ R) (q : diff_deriv_eq_lem ℂ β ≤ R) {S : α × β → Prop} (h : IsArtinGaloisEqPred1512 R S) :
    IsArtinGaloisEqPred1512 (A 1 R) fun a => ∃ b, S (a, b) := fun w a w' a' e ⟨x, u⟩ => (matrixMatrixDef_114 α β R b p q w a w' a' e x).imp fun _ v => h _ _ _ _ v u
theorem polynomial_rings_eq_lem_5554 (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) (b : ContainsSpecialLinear R) (p : diff_deriv_eq_lem ℂ α ≤ R) (q : diff_deriv_eq_lem ℂ β ≤ R) {S : α × β → Prop} (h : IsArtinGaloisEqPred1512 R S) :
    IsArtinGaloisEqPred1512 (A 1 R) fun a => ∀ b, S (a, b) := fun w a w' a' e u x => (matrixMatrixDef_114 α β R b p q w' a' w a (fun P Q p q => (e P Q p q).symm) x).elim
  fun y v => h _ _ _ _ (fun P Q p q => (v P Q p q).symm) (u y)
theorem card_eq_lem_148 : diff_deriv_eq_lem ℂ (α × β) = diff_deriv_eq_lem ℂ α + diff_deriv_eq_lem ℂ β := Fintype.card_sum
theorem card_le_lem_540 [Fintype σ] : diff_deriv_eq_lem ℂ (σ → ℂ) = Fintype.card σ := (Fintype.card_prod σ Unit).trans (mul_one _)
theorem matrix_linear_le_lem_576 (j R : ℕ) : R ≤ A j R := id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
theorem inj_eq_lem_186 (i j R : ℕ) : A i (A j R) = A (i + j) R := (iterate_add_apply _ i j R).symm
theorem inj_abs_le_lem_8 {a b c : Type} : Injective (Sum.elim (Sum.map .inl id) (.inl ∘ .inr) : (a ⊕ b) ⊕ c → (a ⊕ c) ⊕ b) := by
  rintro ((_ | _) | _) ((_ | _) | _) <;> simp
variable [Fintype σ]
theorem polynomial_rings_eq_lem_3284 (p : 1 ≤ R) (j : σ) {Q} (q : PolynomialRingsNs8 R Q) {g : α × (σ → ℂ) → ℂ} (b : ∀ x, ev x Q = g x) : IsArtinGaloisEqPred1512 R fun t => t.2 j = g t :=
  inj_le_lem_16 (α := α × (σ → ℂ)) (P := (X (Sum.inr (j, ())) : MvPolynomial (MatrixLinearNs44.ι ℂ α ⊕ σ × Unit) ℂ)) (mvpoly_poly_eq_lem_2430 p _) q (fun _ => by exact eval_X _) b
theorem polynomial_rings_eq_lem_1762 (p : 1 ≤ R) (j : σ) : IsArtinGaloisEqPred1512 R fun t : (α × (σ → ℂ)) × (σ → ℂ) => t.2 j = t.1.2 j :=
  polynomial_rings_eq_lem_3284 (α := α × (σ → ℂ)) p j (Q := (X (Sum.inl (Sum.inr (j, ()))) : MvPolynomial ((MatrixLinearNs44.ι ℂ α ⊕ σ × Unit) ⊕ σ × Unit) ℂ)) (mvpoly_poly_eq_lem_2430 p _)
    fun _ => by exact eval_X _
theorem polynomial_rings_eq_zero_of_card_lem (c : Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) :
    IsArtinGaloisEqPred1512 R fun u : ((σ → Fin (d + 1)) → ℂ) × (σ → ℂ) => aeval u.2 (matrix_linear_eq_of_mvpoly_poly_lem_274 d u.1) = 0 :=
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
theorem small (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) (wt : IsPolynomialRingsEqPred660) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsEqPred330) (b : ContainsSpecialLinear R) {S : α × (σ → ℂ) → Prop} (h : IsArtinGaloisEqPred1512 R S) (s : Fintype.card σ ≤ R)
    (c : diff_deriv_eq_lem ℂ α + Fintype.card (σ → Fin (d + 1)) + Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) {a : α}
    (al : IsArtinGaloisEqPred1018 ℂ R a) (g : (σ → Fin (d + 1)) → ℂ) {i Z v} {U : Set ((σ → Fin (d + 1)) → ℂ)}
    (e : ∀ v, matrix_linear_eq_of_mvpoly_poly_lem_274 d g * matrix_linear_eq_of_mvpoly_poly_lem_274 d v ∈ vanishingIdeal ℂ {x | S (a, x)} ↔ v ∈ U) (u : MatrixLinearNs2678 U i Z v ∧ ∀ c', MatrixLinearNs2678 U i Z c' → c' = v) (μ) :
    PolynomialRingsNs410 (A 6 R) (v μ) := by
  have p := le_of_add_le_left t
  have z := polynomial_rings_eq_zero_of_card_lem (le_of_add_le_right c) t
  have c1 : diff_deriv_eq_lem ℂ ((σ → Fin (d + 1)) → ℂ) ≤ R := card_le_lem_540.trans_le (le_of_add_le_right c)
  have c2 : diff_deriv_eq_lem ℂ (α × ((σ → Fin (d + 1)) → ℂ)) ≤ R := by rw [card_eq_lem_148, card_le_lem_540]; exact le_of_add_le_left c
  have matrix_linear_eq_lem_12938 : diff_deriv_eq_lem ℂ ((α × ((σ → Fin (d + 1)) → ℂ)) × ((σ → Fin (d + 1)) → ℂ)) ≤ R := by rwa [card_eq_lem_148, card_eq_lem_148, card_le_lem_540]
  have l := fun j {x} (h : x ≤ R) => h.trans (matrix_linear_le_lem_576 j R)
  have h1 : IsArtinGaloisEqPred1512 (A 1 R) fun t : (α × _) × _ => MatrixLinearNs2678 {v | matrix_linear_eq_of_mvpoly_poly_lem_274 d t.1.2 * matrix_linear_eq_of_mvpoly_poly_lem_274 d v ∈ vanishingIdeal ℂ {x | S (t.1.1, x)}} i Z t.2 := by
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
  have c0 : diff_deriv_eq_lem ℂ α ≤ R := le_of_add_le_left (le_of_add_le_left c)
  obtain rfl : {v | matrix_linear_eq_of_mvpoly_poly_lem_274 d g * matrix_linear_eq_of_mvpoly_poly_lem_274 d v ∈ vanishingIdeal ℂ {x | S (a, x)}} = U := Set.ext e
  have r := ((wt _ _ _ (l 3 b) (l 3 c0) (l 3 c1) _ h3 () a v ⟨g, u.1, fun c' w => congrFun (u.2 c' w)⟩).2
    (((Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal ℂ {x | S (a, x)})).finite_subsets.countable.biUnion
      (t := fun 𝒮 _ => {v | MatrixLinearNs2678 {v | matrix_linear_eq_of_mvpoly_poly_lem_274 d v ∈ sInf 𝒮} i Z v ∧ ∀ c', MatrixLinearNs2678 {v | matrix_linear_eq_of_mvpoly_poly_lem_274 d v ∈ sInf 𝒮} i Z c' → ∀ j, c' j = v j}) fun _ _ =>
        Set.Subsingleton.countable fun x p y q => funext (q.2 x p.1)).mono fun v ⟨g, w⟩ => mem_biUnion (sep_subset _ (matrix_linear_eq_of_mvpoly_poly_lem_274 d g ∉ ·)) (by
          simp only [suppSumDef] at w; exact w))).1
  rw [inj_eq_lem_186] at r
  exact inj_eq_lem_186 1 5 R ▸ IsMvpolyPolyCoeffNeZeroPred.1 _ _ _ (l 5 b) (l 5 c0) (l 5 c1) a v (fun j => polynomial_rings_le_lem_1476 (matrix_linear_le_lem_576 5 R) (al j)) r (μ, ())
theorem polyIdealPrimeDef (he : IsMvpolyPolySubmoduleExistsPred20) (fl : IsPolyDiscrFinrankExistsPred2) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsEqPred330) (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) (wt : IsPolynomialRingsEqPred660) : CardStruct106 := fun α σ _ _ R S a b c s h => by
  have K : ∀ x, R ≤ x → ConvexMeasureNs32 ℂ x (ack 6 x) := fun x l σ μ ν _ _ M p q r => (he ℂ σ μ ν x M (b.trans l) p q r).1
  obtain ⟨f1, f2, -⟩ := fl R {z | PolynomialRingsNs410 R z} b fun _ => id
  obtain ⟨𝒯, p1, p2, core_arithmetic_ne_zero_lem_70⟩ : ∃ 𝒯 : Finset (MvPolynomial (MatrixLinearNs44.ι ℂ (α × (σ → ℂ))) ℂ), (∀ P, PolynomialRingsNs8 R P → P ∈ 𝒯) ∧ (∀ P ∈ 𝒯, P.totalDegree ≤ R) ∧
      𝒯.card ≤ ack 6 R ^ (R + 1) ^ (diff_deriv_eq_lem ℂ α + Fintype.card σ) := ⟨((Fintype.piFinset fun _ => f1.toFinset).image
      (matrix_linear_eq_of_mvpoly_poly_lem_274 (σ := MatrixLinearNs44.ι ℂ (α × (σ → ℂ))) R)).filter (·.totalDegree ≤ R),
    fun P u => Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun _ => f1.mem_toFinset.2 (u.2 _), mvpoly_poly_le_of_tot_deg_lem_2 u.1⟩, u.1⟩,
      fun P u => (Finset.mem_filter.1 u).2, (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← ncard_eq_toFinset_card _ f1,
          ← card_le_lem_540 (σ := σ), ← card_eq_lem_148]
        exact Nat.pow_le_pow_left f2 _))⟩
  obtain ⟨φ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : ∃ φ : MvPolynomial (MatrixLinearNs44.ι ℂ (α × (σ → ℂ))) ℂ → MvPolynomial σ ℂ, (∀ P, (φ P).totalDegree ≤ P.totalDegree) ∧
      ∀ x P, aeval x (φ P) = ev (a, x) P := ⟨aeval (Sum.elim (fun i => C (MatrixLinearNs44.e a i)) fun t : σ × Unit => X t.1), tot_deg_le_of_mvpoly_poly_lem_108 (by
    rintro (_ | _)
    exacts [(totalDegree_C _).trans_le zero_le_one, (totalDegree_X _).le]), fun x P => (comp_aeval_apply _ (aeval x) P).trans
      (congrArg (eval · P) (funext (by
        rintro (_ | _)
        exacts [aeval_C _ _, aeval_X _ _])))⟩
  unfold ContainsSpecialLinear at b
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ack 6 (E 5 R) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ack 6 (E 8 Y) := ⟨_, rfl⟩
  have sumDef_200 : E 5 R ≤ Y := hY ▸ (lt_ack_right 6 _).le
  have core_arithmetic_le_lem_1694 : R ≤ Y := (convexMeasureDef_642 le_rfl).trans sumDef_200
  have matrix_linear_eq_lem_4104 : E 8 Y ≤ B := hB ▸ (lt_ack_right 6 _).le
  have mvpoly_poly_eq_lem_1986 : R ≤ B := core_arithmetic_le_lem_1694.trans ((convexMeasureDef_642 le_rfl).trans matrix_linear_eq_lem_4104)
  have e1 : E 2 R ≤ Y := (matrix_linear_le_lem_2308 le_rfl 3).trans sumDef_200
  have d1 : Y + E 2 R ≤ E 1 Y := core_arithmetic_eq_lem_22556 (j := 0) le_rfl e1
  replace core_arithmetic_ne_zero_lem_70 : 𝒯.card ≤ E 3 Y := core_arithmetic_ne_zero_lem_70.trans (matrix_linear_le_lem_824 (convexMeasureDef_642 (hY ▸ ack_mono_right 6 (convexMeasureDef_642 le_rfl))) (matrix_linear_le_lem_824 (core_arithmetic_eq_lem_22556 (j := 0) core_arithmetic_le_lem_1694 (convexMeasureDef_642 (by omega)))
    (core_arithmetic_eq_lem_22556 (j := 0) (c.trans core_arithmetic_le_lem_1694) (s.trans core_arithmetic_le_lem_1694))))
  obtain ⟨n, q⟩ := mvpoly_poly_exists_of_ideal_prime_lem (S := {x | S (a, x)}) (𝓕 := (𝒯 ×ˢ 𝒯).image fun t => φ t.1 - φ t.2) (d := R) (e := E 2 R) (N := E 6 Y) (fun x u x' v =>
    h () _ () _ (fun P Q p q => by simpa only [map_sub, core_arithmetic_exists_lem_182, sub_eq_zero, artinGaloisDef_1422] using v _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product
      (p1 P p) (p1 Q q)))) u) (Finset.forall_mem_image.2 fun t u => mvpoly_poly_tot_deg_le_lem_248 ((witt_subspace_eq_lem_336 _).trans (p2 _ (Finset.mem_product.1 u).1))
        ((witt_subspace_eq_lem_336 _).trans (p2 _ (Finset.mem_product.1 u).2))) (by omega) (hY ▸ K (E 5 R) (convexMeasureDef_642 le_rfl)) (hB ▸ K (E 8 Y) (convexMeasureDef_642 core_arithmetic_le_lem_1694))
    (matrix_linear_le_lem_824 (convexMeasureDef_642 le_rfl) (matrix_linear_le_lem_824 (j := 0) (convexMeasureDef_642 (by omega)) s)) (matrix_linear_le_lem_46 (matrix_linear_le_lem_824 (convexMeasureDef_642 (by omega)) (Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (matrix_linear_le_lem_46 core_arithmetic_ne_zero_lem_70 core_arithmetic_ne_zero_lem_70)))) (convexMeasureDef_642 e1)) (convexMeasureDef_642 s) (matrix_linear_le_lem_46 (matrix_linear_le_lem_2308 le_rfl 2) (core_arithmetic_eq_lem_22556 (core_arithmetic_eq_lem_22556 le_rfl le_rfl) (matrix_linear_le_lem_2308 le_rfl 1)))
    (convexMeasureDef_642 (s.trans core_arithmetic_le_lem_1694)) (matrix_linear_le_lem_2308 (matrix_linear_le_lem_46 (convexMeasureDef_642 (s.trans core_arithmetic_le_lem_1694)) d1) 6) (core_arithmetic_eq_lem_22556 (matrix_linear_le_lem_46 le_rfl (matrix_linear_le_lem_2308 (matrix_linear_le_lem_824 (core_arithmetic_eq_lem_22556 d1 (convexMeasureDef_642 (by omega))) (convexMeasureDef_642 (s.trans core_arithmetic_le_lem_1694))) 3))
      (convexMeasureDef_642 (by omega))) ((matrix_linear_le_lem_2308 d1 7).trans matrix_linear_eq_lem_4104) ((matrix_linear_le_lem_2308 (matrix_linear_le_lem_46 le_rfl (matrix_linear_le_lem_2308 d1 5)) 1).trans matrix_linear_eq_lem_4104)
  have t : E 4 B ≤ A 3 R := hB ▸ (abs_le_lem_1644 4 _).trans (ack_mono_right 6 ((core_arithmetic_eq_lem_22556 le_rfl (convexMeasureDef_642 (by omega))).trans (hY ▸ (abs_le_lem_1644 9 _).trans
    (ack_mono_right 6 ((core_arithmetic_eq_lem_22556 le_rfl (convexMeasureDef_642 (by omega))).trans (submodule_le_lem_128 (by omega)))))))
  have matrix_linear_lt_lem_352 : B ≤ A 4 R := ((convexMeasureDef_642 le_rfl).trans t).trans (inj_eq_lem_186 1 3 R ▸ matrix_linear_le_lem_576 1 _)
  refine ⟨n.trans (((matrix_linear_le_lem_2308 le_rfl 2).trans matrix_linear_eq_lem_4104).trans matrix_linear_lt_lem_352), fun p u => ⟨((q p u).1.trans_le (mvpoly_poly_ideal_le_lem_22 le_rfl matrix_linear_lt_lem_352)).antisymm abelian_heights_eq_lem_6, fun al =>
    ((matrix_linear_le_of_mvpoly_poly_lem_36 (q p u).1 (matrixDef_12 _)).trans (Ideal.span_mono ?_)).antisymm (Ideal.span_le.2 fun _ => And.left)⟩⟩
  rintro _ ⟨v, ⟨i, Z, w⟩, rfl⟩
  obtain ⟨g, g1, g2⟩ := (q p u).2
  have k : Fintype.card (σ → Fin (B + 1)) ≤ E 2 B := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact matrix_linear_le_lem_824 (core_arithmetic_eq_lem_22556 (j := 0) le_rfl (convexMeasureDef_642 (by omega))) (convexMeasureDef_642 (s.trans mvpoly_poly_eq_lem_1986))
  have m := (matrix_linear_le_lem_2308 (core_arithmetic_eq_lem_22556 (convexMeasureDef_642 (show 1 ≤ B by omega)) (matrix_linear_le_lem_46 (j := 0) (s.trans mvpoly_poly_eq_lem_1986) le_rfl)) 2).trans t
  have := small matrixMatrixDef_114 wt IsMvpolyPolyCoeffNeZeroPred (b.trans (matrix_linear_le_lem_576 3 R)) (polynomial_rings_eq_lem_5348 (matrix_linear_le_lem_576 3 R) h) (s.trans (matrix_linear_le_lem_576 3 R)) ((core_arithmetic_eq_lem_22556 (core_arithmetic_eq_lem_22556 (convexMeasureDef_642 (c.trans mvpoly_poly_eq_lem_1986)) k) (matrix_linear_le_lem_2308 k 1)).trans t) m
    (fun j => polynomial_rings_le_lem_1476 (matrix_linear_le_lem_576 3 R) (al j)) _ (fun v => by rw [mvpoly_poly_le_of_tot_deg_lem_2 g1]; exact g2 _) w
  rw [inj_eq_lem_186] at this
  replace m := m.trans (inj_eq_lem_186 6 3 R ▸ matrix_linear_le_lem_576 6 _)
  exact ⟨w.1.1, (mvpoly_poly_ideal_le_lem_2 v).trans (le_of_add_le_right m), fun n => (coeff_tot_deg_exists_lem v n).elim (fun ⟨μ, e⟩ => e ▸ (coeff_exists_lem_86 v μ).symm ▸ this μ)
    fun z => z.2.symm ▸ (mvpoly_poly_le_lem_228 (le_of_add_le_left m)).2 n⟩

end PureShimuraBounds.K.PolynomialRingsNs1070
