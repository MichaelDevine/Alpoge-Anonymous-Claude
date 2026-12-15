import Proofs.PolynomialRings.EffectiveFormFinrankLePred56
import Proofs.PolynomialRings.PolynomialRingsNs2192AbelianHeightsLe

set_option autoImplicit false

noncomputable section

namespace ProjectiveVarieties.E.MatrixLinearNs1124
open MvPolynomial PolynomialRingsNs1080 PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192

theorem tot_deg_le_of_mvpoly_poly_lem_176 {J V : Type} [Fintype J] (G : J → MvPolynomial V ℂ) (f : MvPolynomial J ℂ) {N : ℕ}
    (h : ∀ j, (G j).totalDegree ≤ N) : (aeval G f).totalDegree ≤ f.totalDegree * N := by
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun d m => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h j))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((Finsupp.sum_fintype d (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree m))

theorem det_tot_deg_le_of_mvpoly_poly_lem_2 {V : Type} {p N : ℕ} (M : Matrix (Fin p) (Fin p) (MvPolynomial V ℂ)) (h : ∀ i j, (M i j).totalDegree ≤ N) :
    M.det.totalDegree ≤ p * N := by
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun s _ => (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ N fun i _ => h _ _).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

variable (K : ArtinGaloisNs206) {Γ Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {V J J' : Γ.α → Type} [∀ a, InjTypeclass (V a)] [∀ a, InjTypeclass (J a)] [∀ a, InjTypeclass (J' a)]
  {f g : ∀ a, MvPolynomial (V a) ℂ} {G : ∀ a, J a → MvPolynomial (V a) ℂ} {G' : ∀ a, J' a → MvPolynomial (V a) ℂ}
  {N : Γ.α → ℕ}
include K

theorem matrix_linear_prop_of_tot_deg_lem (n : PolynomialRingsNs1072 Γ N) (d : ∀ a, (f a).totalDegree ≤ N a) (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ x : ∀ b, V (σ b) → ℂ, IsPolynomialRingsEqPred490 Δ x →
    WittSubspaceNs282 Δ fun b => eval (x b) (f (σ b))) : CoreArithmeticNs1462 Γ f := ⟨⟨N, n, d⟩, h _ _ (IsMvpolyPolyLtPred22 K Γ V) _ (artin_galois_eq_zero_lem K Γ V)⟩

theorem matrix_linear_eq_lem_13124 (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ j : ∀ b, J (σ b), PolynomialRingsNs280 Δ j → CoreArithmeticNs1462 Δ fun b => G (σ b) (j b)) :
    CoreArithmeticNs1462 (Γ.primeDef_258 J) fun z => G z.1 z.2 := h _ _ (polynomial_rings_eq_lem_68 K Γ J) _ (polynomial_rings_eq_lem_96 K Γ J)

theorem matrix_linear_eq_lem_404 (m : ArtinGaloisNs82 Γ Δ σ) (h : CoreArithmeticNs1462 (Γ.primeDef_258 J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : PolynomialRingsNs280 Δ j) :
    CoreArithmeticNs1462 Δ fun b => G (σ b) (j b) := (polynomial_rings_eq_lem_3520 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)

theorem tot_deg_sum_exists_lem [∀ a, Fintype (J a)] (t : SchemesCurvesNs588 Γ J) (h : CoreArithmeticNs1462 (Γ.primeDef_258 J) fun z => G z.1 z.2) :
    ∃ N, PolynomialRingsNs1072 Γ N ∧ ∀ a, ∑ j, (G a j).totalDegree ≤ N a ∧ ∀ j, (G a j).totalDegree ≤ N a := by
  obtain ⟨⟨N, n, d⟩, -⟩ := h
  have k : ∀ a, ∑ j, (G a j).totalDegree ≤ ∑ j, N ⟨a, j⟩ := fun a => Finset.sum_le_sum fun j _ => d ⟨a, j⟩
  exact ⟨fun a => ∑ j, N ⟨a, j⟩, (K.num.2.2.2.2 Γ J t).1 (fun a j => N ⟨a, j⟩) n, fun a => ⟨k a, fun j =>
    (Finset.single_le_sum (f := fun j => (G a j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (k a)⟩⟩

theorem mvpoly_poly_tot_deg_eq_lem_10 {i : ∀ a, V a} (h : PolynomialRingsNs280 Γ i) : CoreArithmeticNs1462 Γ fun a => X (i a) :=
  matrix_linear_prop_of_tot_deg_lem K (IsAbelianHeightsLePred24 1) (fun _ => (totalDegree_X _).le) fun _ _ m _ hx => polynomial_rings_eq_lem_5966 (core_arithmetic_eq_lem_4396 K hx (coeffDef_22 K m h)) fun _ => eval_X _

theorem mvpoly_poly_tot_deg_eq_lem_16 {t : Γ.α → ℂ} (h : WittSubspaceNs282 Γ t) : CoreArithmeticNs1462 Γ fun a => (C (t a) : MvPolynomial (V a) ℂ) :=
  matrix_linear_prop_of_tot_deg_lem K (IsAbelianHeightsLePred24 0) (fun _ => (totalDegree_C _).le) fun _ _ m _ _ => polynomial_rings_eq_lem_5966 (mvpolyPolyIdealDef_116 K m h) fun _ => eval_C _

theorem matrix_linear_eq_lem_8448 (h : CoreArithmeticNs1462 Γ f) (h' : CoreArithmeticNs1462 Γ g) : CoreArithmeticNs1462 Γ fun a => f a + g a := by
  obtain ⟨⟨N, n, d⟩, t⟩ := h
  obtain ⟨⟨N', n', d'⟩, t'⟩ := h'
  exact ⟨⟨_, polynomial_rings_eq_lem_2428 K n n', fun a => (totalDegree_add _ _).trans (max_le ((d a).trans (Nat.le_add_right _ _))
    ((d' a).trans (Nat.le_add_left _ _)))⟩, polynomial_rings_eq_lem_5966 (ad K t t') fun _ => map_add _ _ _⟩

theorem matrix_linear_eq_lem_7136 (h : CoreArithmeticNs1462 Γ f) (k : PolynomialRingsNs1072 Γ N) : CoreArithmeticNs1462 Γ fun a => f a ^ N a := by
  obtain ⟨⟨N', n, d⟩, t⟩ := h
  exact ⟨⟨_, polynomial_rings_le_lem_1772 K k n, fun a => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (d a))⟩,
    polynomial_rings_eq_lem_5966 (tensorPower K t (mvpoly_poly_eq_lem_1152 K (IsMvpolyPolyLtPred22 K Γ V) k)) fun _ => map_pow _ _ _⟩

variable [∀ a, Fintype (V a)] (v : SchemesCurvesNs588 Γ V)
include v

theorem matrix_linear_eq_lem_11562 (m : ArtinGaloisNs82 Γ Δ σ) (h : CoreArithmeticNs1462 (Γ.primeDef_258 J) fun z => G z.1 z.2) {x : ∀ b, V (σ b) → ℂ} (hx : IsPolynomialRingsEqPred490 Δ x) :
    IsPolynomialRingsEqPred490 Δ fun b j => eval (x b) (G (σ b) j) :=
  polynomial_rings_eq_lem_6780 K fun _ _ m' _ hj => poly_eq_of_mvpoly_lem_20 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m') v) (matrix_linear_eq_lem_404 K (computable_eq_lem_48 K m m') h hj) (polynomial_rings_eq_lem_934 K m' hx)

theorem det_prop_of_matrix_lem_56 (mvpolyPolyDef_182 : IsFinrankLePred56) {p : Γ.α → ℕ} {M : ∀ a, Fin (p a) × Fin (p a) → MvPolynomial (V a) ℂ} (hp : PolynomialRingsNs1072 Γ p)
    (h : CoreArithmeticNs1462 (Γ.primeDef_258 fun a => Fin (p a) × Fin (p a)) fun z => M z.1 z.2) : CoreArithmeticNs1462 Γ fun a => (Matrix.of fun i j => M a (i, j)).det := by
  obtain ⟨N, n, d⟩ := tot_deg_sum_exists_lem K (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K hp) (artinGaloisDef_1050 K hp)) h
  exact matrix_linear_prop_of_tot_deg_lem K (polynomial_rings_le_lem_1772 K hp n) (fun a => det_tot_deg_le_of_mvpoly_poly_lem_2 _ fun i j => (d a).2 (i, j)) fun _ _ m _ hx =>
    polynomial_rings_eq_lem_5966 (mvpolyPolyDef_182.2.2.2 _ _ _ (mvpoly_poly_eq_lem_1152 K m hp) (matrix_linear_eq_lem_11562 K v m h hx)) fun _ => RingHom.map_det _ _

variable [∀ a, Fintype (J a)] (t : SchemesCurvesNs588 Γ J) (h : CoreArithmeticNs1462 (Γ.primeDef_258 J) fun z => G z.1 z.2)
include t h

theorem sum_eq_lem_1982 : CoreArithmeticNs1462 Γ fun a => ∑ j, G a j := by
  obtain ⟨N, n, d⟩ := tot_deg_sum_exists_lem K t h
  exact matrix_linear_prop_of_tot_deg_lem K n (fun a => totalDegree_finsetSum_le fun j _ => (d a).2 j) fun _ _ m _ hx =>
    polynomial_rings_eq_lem_5966 (matrix_linear_le_lem_2338 K (polynomial_rings_eq_lem_6492 K m t) (matrix_linear_eq_lem_11562 K v m h hx)) fun _ => map_sum _ _ _

theorem prod_eq_lem_10 : CoreArithmeticNs1462 Γ fun a => ∏ j, G a j := by
  obtain ⟨N, n, d⟩ := tot_deg_sum_exists_lem K t h
  exact matrix_linear_prop_of_tot_deg_lem K n (fun a => (totalDegree_finsetProd _ _).trans (d a).1) fun _ _ m _ hx =>
    polynomial_rings_eq_lem_5966 (card_abs_prod_le_lem K (polynomial_rings_eq_lem_6492 K m t) (matrix_linear_eq_lem_11562 K v m h hx)) fun _ => map_prod _ _ _

theorem matrix_linear_eq_of_mvpoly_poly_lem_226 {f : ∀ a, MvPolynomial (J a) ℂ} (hf : CoreArithmeticNs1462 Γ f) : CoreArithmeticNs1462 Γ fun a => aeval (G a) (f a) := by
  obtain ⟨N, n, d⟩ := tot_deg_sum_exists_lem K t h
  obtain ⟨N', n', d'⟩ := hf.1
  exact matrix_linear_prop_of_tot_deg_lem K (polynomial_rings_le_lem_1772 K n' n) (fun a => (tot_deg_le_of_mvpoly_poly_lem_176 _ _ (d a).2).trans (Nat.mul_le_mul_right _ (d' a))) fun _ _ m _ hx =>
    polynomial_rings_eq_lem_5966 (poly_eq_of_mvpoly_lem_20 K (polynomial_rings_eq_lem_6492 K m t) (polynomial_rings_eq_lem_3520 K m hf) (matrix_linear_eq_lem_11562 K v m h hx)) fun _ => eval₂Hom_bind₁ _ _ _ _

theorem matrix_linear_eq_lem_1258 (h' : CoreArithmeticNs1462 (Γ.primeDef_258 J') fun z => G' z.1 z.2) :
    CoreArithmeticNs1462 (Γ.primeDef_258 fun a => J a ⊕ J' a) fun z => Sum.elim (G z.1) (G' z.1) z.2 := by
  obtain ⟨N, ⟨r, pr, e⟩, d⟩ := h.1
  obtain ⟨N', ⟨r', val_fld_4360, e'⟩, d'⟩ := h'.1
  have q : Primrec fun c : ℕ => c.unpair.1.pair (c.unpair.2 / 2) := Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.nat_div.comp (Primrec.snd.comp Primrec.unpair) (.const 2))
  have up : ∀ a n c : ℕ, c / 2 = n → (a.pair c).unpair.1.pair ((a.pair c).unpair.2 / 2) = a.pair n := fun a n c e => by
    rw [Nat.unpair_pair, e]
  refine matrix_linear_prop_of_tot_deg_lem K (Γ := Γ.primeDef_258 fun a => J a ⊕ J' a) (V := fun z => V z.1) ⟨_, Primrec.nat_add.comp (pr.comp q) (val_fld_4360.comp q), fun _ => rfl⟩ ?_
    fun Δ σ m x hx => ?_
  · rintro ⟨a, j | j⟩
    · refine ((d ⟨a, j⟩).trans_eq ((e ⟨a, j⟩).trans (congrArg r ?_))).trans (Nat.le_add_right _ _)
      exact (up (Γ.enc a) (InjTypeclass.cd j) (2 * InjTypeclass.cd j) (by omega)).symm
    · refine ((d' ⟨a, j⟩).trans_eq ((e' ⟨a, j⟩).trans (congrArg r' ?_))).trans (Nat.le_add_left _ _)
      exact (up (Γ.enc a) (InjTypeclass.cd j) (2 * InjTypeclass.cd j + 1) (by omega)).symm
  · have m' := computable_eq_lem_48 K (polynomial_rings_eq_lem_68 K Γ fun a => J a ⊕ J' a) m
    refine polynomial_rings_eq_lem_5966 (core_arithmetic_eq_lem_4396 K (derivCoeffSumDef K (polynomial_rings_eq_lem_6492 K m' t) (matrix_linear_eq_lem_11562 K v m' h hx) (matrix_linear_eq_lem_11562 K v m' h' hx)) (coeffDef_22 K m (polynomial_rings_eq_lem_96 K Γ fun a => J a ⊕ J' a))) fun b => ?_
    show eval (x b) (Sum.elim _ _ (σ b).2) = Sum.elim _ _ (σ b).2
    rcases (σ b).2 with j | j <;> rfl

theorem abs_ne_zero_lem_62 : AbelianHeightsNs16 Γ fun a => {x | x ≠ 0 ∧ ∀ j, eval x (G a j) = 0} :=
  matrix_linear_eq_lem_6810 K (matrix_linear_not_lem K (val_iff_lem_150 K (polynomial_rings_eq_lem_6492 K (IsMvpolyPolyLtPred22 K Γ V) v) (artin_galois_eq_zero_lem K Γ V) (y := fun _ _ => 0) (absDef_12 K _)))
    (polynomial_rings_eq_lem_2910 K (polynomial_rings_eq_lem_6492 K (IsMvpolyPolyLtPred22 K Γ V) t) (eq K (matrix_linear_eq_lem_11562 K v (IsMvpolyPolyLtPred22 K Γ V) h (artin_galois_eq_zero_lem K Γ V)) (absDef_12 K _)))

omit t [∀ a, Fintype (J a)] in
theorem matrix_det_deriv_eq_lem_22 (mvpolyPolyDef_182 : IsFinrankLePred56) {c : Γ.α → ℕ} (hc : PolynomialRingsNs1072 Γ c) :
    CoreArithmeticNs1462 (Γ.primeDef_258 fun a => (Fin (c a) → J a) × (Fin (c a) → V a)) fun z =>
      (Matrix.of fun i j => pderiv (z.2.2 j) (G z.1 (z.2.1 i))).det :=
  matrix_linear_eq_lem_13124 K (G := fun a (u : (Fin (c a) → J a) × (Fin (c a) → V a)) => (Matrix.of fun i j => pderiv (u.2 j) (G a (u.1 i))).det)
    fun _ σ m u hu => det_prop_of_matrix_lem_56 K (polynomial_rings_eq_lem_6492 K m v) mvpolyPolyDef_182 (M := fun b w => pderiv ((u b).2 w.2) (G (σ b) ((u b).1 w.1))) (mvpoly_poly_eq_lem_1152 K m hc)
      (matrix_linear_eq_lem_13124 K (G := fun b (w : Fin (c (σ b)) × Fin (c (σ b))) => pderiv ((u b).2 w.2) (G (σ b) ((u b).1 w.1))) fun _ _ m' _ hw =>
        deriv_eq_lem_552 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m') v) (matrix_linear_eq_lem_404 K (computable_eq_lem_48 K m m') h (complexAnalyticDef_4 K (coeffDef_22 K m' (polynomial_rings_eq_lem_5398 K hu).1) (polynomial_rings_eq_lem_5398 K hw).1))
          (complexAnalyticDef_4 K (coeffDef_22 K m' (polynomial_rings_eq_lem_5398 K hu).2) (polynomial_rings_eq_lem_5398 K hw).2))

end ProjectiveVarieties.E.MatrixLinearNs1124
