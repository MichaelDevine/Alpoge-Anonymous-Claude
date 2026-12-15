import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.PolynomialRings.WittSubspaceNs178PolynomialRingsLe
import Proofs.PolynomialRings.MatrixLinearSysNsClosedPolynomialRingsEq

set_option autoImplicit false
namespace MatrixLinearNs2554.WittSubspaceNs178
end MatrixLinearNs2554.WittSubspaceNs178
namespace CoreArithmeticNs1970.WittSubspaceNs178
open MatrixLinearNs2554 MatrixLinearNs2554.WittSubspaceNs178
export MatrixLinearNs2554.WittSubspaceNs178 (abelian_heights_eq_of_mvpoly_poly_lem_10 witt_subspace_eq_of_mvpoly_poly_lem_124 witt_subspace_eq_of_mvpoly_poly_lem_270 ev mvpoly_poly_eq_lem_994 witt_subspace_eq_lem_2502 witt_subspace_eq_lem_2414 schemes_curves_eq_lem_1672 val_iff_lem_160 det_prod_eq_lem_4 subsetLogPrice polynomial_rings_exists_of_prime_lem_14 matrix_linear_le_lem_368 witt_subspace_iff_lem_76 ArtinGaloisNs2824 witt_subspace_le_of_fin_place_lem_126 core_arithmetic_le_lem_60 witt_subspace_eq_of_fin_place_val_lem witt_subspace_exists_of_inf_place_lem_2 witt_subspace_exists_of_fin_place_lem_8 coeff_abs_eq_zero_lem witt_subspace_le_lem_228 mvpoly_poly_ne_zero_lem_304 witt_subspace_eq_of_mvpoly_poly_lem_58 witt_subspace_eq_of_mvpoly_poly_lem_278 witt_subspace_prop_of_mvpoly_poly_lem_168 polynomial_rings_le_lem_1686 matrixLinearDef_1116)
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs Matrix MatrixLinearNs2160 PolynomialRingsNs1172 PolynomialRingsNs1172.C.PolynomialRingsNs568 Arithmetic2.V.EffectiveForm NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] PolynomialRingsNs1172.absDef_436

theorem up {E E' : Type} [Field E] [Field E'] (j : E →+* E') {a : E} {N : ℕ} (h : IsIntegral ℤ (N * a) ∧ ∀ v : InfinitePlace E, v a ≤ N) :
    IsIntegral ℤ (N * j a) ∧ ∀ v : InfinitePlace E', v (j a) ≤ N := ⟨by simpa using map_isIntegral_int j h.1, fun v => h.2 (v.comap j)⟩
theorem witt_subspace_eq_of_fin_place_val_lem_2 {σ L K E : Type} [Fintype σ] [Nonempty σ] [Field L] [Field K] [Field E] [NumberField E] (p : FinitePlace E) {O : ValuationSubring L}
    {f : K →+* L} {f' : E →+* L} (o : O.comap f' = ArtinGaloisNs2824 p) {s : σ → K} {s' : σ → E} {ξ : K} {val_fld_48 : E} {e : ℕ} (u : ∀ k, f' (s' k) = f (s k))
    (v : f' val_fld_48 = f ξ) (h : valDef_34 (O.comap f) s = (O.comap f).valuation ξ ^ e) : ⨆ k, p (s' k) = p val_fld_48 ^ e := by
  have l : ∀ a b a' b', f' a' = f a → f' b' = f b → (O.comap f).valuation a ≤ (O.comap f).valuation b → p a' ≤ p b' := fun a b a' b' x y h => by
    rw [PolynomialRingsNs1896.val_iff_lem_42, ← x, ← y, ← PolynomialRingsNs1896.val_iff_lem_42, o] at h
    obtain ⟨t, e⟩ := ((ArtinGaloisNs2824 p).valuation_le_iff _ _).1 h
    rw [← e, map_mul]
    exact mul_le_of_le_one_left (apply_nonneg _ _) t.2
  replace v : f' (val_fld_48 ^ e) = f (ξ ^ e) := by rw [map_pow, map_pow, v]
  rw [← map_pow] at h ⊢
  obtain ⟨k, -, m⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun k => (O.comap f).valuation (s k)
  exact (ciSup_le fun j => l _ _ _ _ (u j) v ((Finset.le_sup (f := fun k => (O.comap f).valuation (s k)) (Finset.mem_univ j)).trans_eq h)).antisymm
    ((l _ _ _ _ v (u k) (h.symm.trans m).le).trans (Finite.le_ciSup (fun k => p (s' k)) k))
theorem witt_subspace_prop_of_mvpoly_poly_lem_278 {L τ κ Λ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g : ℕ} {w : κ → L}
    (al : ArtinGaloisStruct436) (matrixDef_896 : MvpolyPolyCoeffStruct26) (sp : IsPolynomialRingsExistsPred454) [Fintype Λ] {ι C : Type} [Finite ι] [Fintype C] {Z : C → Type} [∀ c, Fintype (Z c)]
    (S : τ → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (o : ∀ c, Z c) (n m : ∀ c, Z c → MvPolynomial (κ ⊕ Λ) ℤ)
    (h : B.ConvexMeasureNs1988 g (w ∘ S) w) (g1 : 1 ≤ g) (c1 : card Λ ≤ g) (c2 : card C ≤ g) (matrix_linear_eq_lem_12938 : ∀ c, card (Z c) ≤ g) (mvpoly_poly_eq_lem_1986 : ∀ a, Bounded2 g (F a))
    (polynomial_rings_eq_lem_4406 : ∀ c l, Bounded2 g (n c l) ∧ Bounded2 g (m c l)) (f : ∀ a, ev w (fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none)
    (m0 : ∀ c l, ev w (fun l => (lam l : L)) (m c l) ≠ 0) (v : ∀ c O, Over ℚ O →
      (∀ l, ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l) ∈ O) →
        O.valuation (ev w (fun l => (lam l : L)) (n c (o c)) / ev w (fun l => (lam l : L)) (m c (o c))) = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E) (N : ℕ), CoreArithmeticNs930 (T 120 g) mu ∧ 0 < N ∧ N ≤ T 120 g ∧
      (∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), Specialises w x → ∀ a, ev x (j ∘ mu) (F (some a)) = 0) ∧
      ∀ (E' : Type) [Field E'] [NumberField E'] (j : E →+* E') (x : κ → E'),
      Specialises w x → ¬Exceptional (T 120 g) (x ∘ S) → ev x (j ∘ mu) (F none) ≠ 0 ∧ ∀ c, (∀ l, ev x (j ∘ mu) (m c l) ≠ 0) →
        (∀ p : InfinitePlace E', (∀ l, p (ev x (j ∘ mu) (n c l) / ev x (j ∘ mu) (m c l)) ≤ 1) →
          1 ≤ N * p (ev x (j ∘ mu) (n c (o c)) / ev x (j ∘ mu) (m c (o c)))) ∧ ∀ p : FinitePlace E',
            (∀ l, p (ev x (j ∘ mu) (n c l) / ev x (j ∘ mu) (m c l)) ≤ 1) → p N ≤ p (ev x (j ∘ mu) (n c (o c)) / ev x (j ∘ mu) (m c (o c))) := by
  classical
  have a0 : ∀ j k, Le j (T k g) g := fun j k => Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 k g)
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun c => matrixDef_896 ℚ L τ (Z c) (T 8 g) (w ∘ S) _ ⟨h.1, (add_le_add (le_of_add_le_left h.2.1) (matrix_linear_eq_lem_12938 c)).trans
    (tensorLiouvilleDef_134 1 0 ((a0 0 0).add (a0 0 0))), fun l => witt_subspace_eq_of_mvpoly_poly_lem_58 al h g1 lam (polynomial_rings_eq_lem_4406 c l).1 (polynomial_rings_eq_lem_4406 c l).2 (m0 c l)⟩ {o c}
      fun O a b => ⟨_, Finset.mem_singleton_self _, v c O a b⟩
  have d1 : Le 0 (T 39 g) (T 30 (T 8 g)) := Le.coreArithmeticDef_56 (coeff_abs_eq_zero_lem le_rfl)
  generalize T 30 (T 8 g) = d at witt_subspace_eq_lem_336 d1
  choose t ht using fun c => polynomial_rings_exists_of_prime_lem_14 (witt_subspace_eq_lem_336 c (o c)) fun l => ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l)
  have d2 : Le 3 (T 39 g) ((d + 1) ^ g) := (d1.add Le.abelian_heights_le_lem_14).pow (a0 _ _)
  have d3 := d1.mul (a0 _ _)
  obtain ⟨r, hr⟩ : ∃ r : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ P, Bounded2 g P → Bounded2 g (r P)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu P, ev x mu (r P) = ev x (mu ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun P b => mvpoly_poly_eq_lem_2522 b _, fun _ _ x mu P => witt_subspace_eq_of_mvpoly_poly_lem_270 x mu _ _ P⟩
  obtain ⟨K, linear_recurrence_eq_lem_476, k⟩ : ∃ K : C → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ c, Bounded2 (T 46 g) (K c)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu c, (∀ l, ev x (mu ∘ inl) (m c l) ≠ 0) → (ev x mu (K c) = 0 ↔
        ev x (mu ∘ inl) (n c (o c)) / ev x (mu ∘ inl) (m c (o c)) * subsetLogPrice (fun μ => mu (inr ⟨c, μ⟩))
          (fun l => ev x (mu ∘ inl) (n c l) / ev x (mu ∘ inl) (m c l)) = 1) := by
    have s : g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1 ≤ T 46 g :=
      tensorLiouvilleDef_134 7 39 (((a0 _ _).add ((Le.add Le.abelian_heights_le_lem_14 ((a0 _ _).mul (d3.add d3))).add d2.mono)).add Le.abelian_heights_le_lem_14)
    refine ⟨fun c => matrix_linear_le_lem_368 (o c) (fun μ => X (inr (inr ⟨c, μ⟩))) (fun l => r (n c l)) fun l => r (m c l), fun c => mvpoly_poly_eq_lem_512 s
      (witt_subspace_eq_of_mvpoly_poly_lem_278 (υ := κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) (d := d) (o := o c) (c := fun μ => inr (inr ⟨c, μ⟩))
        (fun l => hr.1 _ (polynomial_rings_eq_lem_4406 c l).1) (fun l => hr.1 _ (polynomial_rings_eq_lem_4406 c l).2) (matrix_linear_eq_lem_12938 c)),
      fun Ω _ x mu c z => ?_⟩
    have := witt_subspace_iff_lem_76 (ev x mu) (d := d) (o := o c) (c := fun μ => X (inr (inr ⟨c, μ⟩))) (n := fun l => r (n c l))
      (m := fun l => r (m c l)) fun l => by rw [hr.2]; exact z l
    simpa only [hr.2, witt_subspace_eq_lem_2414] using this
  obtain ⟨E, _, _, mu, ⟨s1, s2, N, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560⟩, u⟩ := sp L τ κ (Λ ⊕ Σ c, Z c → Fin (d + 1)) (ι ⊕ C) (T 46 g) w S
    (Sum.elim lam fun i => t i.1 i.2) (fun a => a.elim (r (F none)) (Sum.elim (fun a => r (F (some a))) K)) (mvpoly_poly_ne_zero_lem_304 h (core_arithmetic_le_lem_3080 _ _)) (by
        rw [Fintype.card_sum, Fintype.card_sigma]
        exact (add_le_add c1 ((Finset.sum_le_card_nsmul _ _ ((d + 1) ^ g) fun c _ => by
          simpa using Nat.pow_le_pow_right d.succ_pos (matrix_linear_eq_lem_12938 c)).trans (Nat.mul_le_mul_right _ c2))).trans
            (tensorLiouvilleDef_134 5 39 ((a0 _ _).add ((a0 _ _).mul d2)))) (by
      rintro (_ | a | c)
      exacts [mvpoly_poly_eq_lem_512 (core_arithmetic_le_lem_3080 _ _) (hr.1 _ (mvpoly_poly_eq_lem_1986 none)), mvpoly_poly_eq_lem_512 (core_arithmetic_le_lem_3080 _ _) (hr.1 _ (mvpoly_poly_eq_lem_1986 (some a))), linear_recurrence_eq_lem_476 c]) (by
      rintro (_ | a | c) <;> simp only [mvpoly_poly_eq_lem_994, Option.elim, elim_inl, elim_inr, hr.2]
      · exact iff_of_false (fun z => (f none).1 z rfl) (· rfl)
      · exact iff_of_true ((f (some a)).2 nofun) nofun
      have := core_arithmetic_exists_lem_182 c
      rw [Finset.sum_singleton, ← ht] at this
      refine iff_of_true ((k L w _ c ?_).2 ?_) nofun
      exacts [m0 c, this])
  simp only [mvpoly_poly_eq_lem_994, Option.elim, Sum.forall, elim_inl, elim_inr, hr.2] at u
  have l : T 60 (T 46 g) ≤ T 107 g := coeff_abs_eq_zero_lem le_rfl
  have l' : T 60 (T 46 g) ≤ T 120 g := coeff_abs_eq_zero_lem le_rfl
  refine ⟨E, _, ‹_›, mu ∘ inl, (d + 1) ^ g * N, ⟨s1.trans l', s2.trans (Nat.cast_le.2 l'), N, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180.trans l', fun i => witt_subspace_le_lem_560 _⟩,
    by positivity, tensorLiouvilleDef_134 1 107 ((Le.coreArithmeticDef_56 (tensorLiouvilleDef_134 3 39 d2)).mul (Le.coreArithmeticDef_56 (witt_subspace_eq_lem_3180.trans l))),
    fun Ω _ j x e => (u Ω j x e).1.1, fun E' _ _ j x e z => ⟨fun i => z (witt_subspace_le_lem_228 ((u E' j x e).2 i) l'), fun c i => ?_⟩⟩
  have := (k E' x (j ∘ mu) c i).1 ((u E' j x e).1.2 c)
  exact ⟨fun p b => core_arithmetic_le_lem_60 p (fun μ => (up j (witt_subspace_le_lem_560 _)).2 p) b this (Nat.pow_le_pow_right d.succ_pos (matrix_linear_eq_lem_12938 c)),
    fun p b => witt_subspace_le_of_fin_place_lem_126 p (fun μ => (up j (witt_subspace_le_lem_560 _)).1) b this _⟩
theorem ht (al : ArtinGaloisStruct436) (matrixDef_896 : MvpolyPolyCoeffStruct26) (lo : IsCompactNormExistsPred) (sp : IsPolynomialRingsExistsPred454) (core_arithmetic_eq_lem_10620 : IsTotDegExistsPred4) (matrixMatrixDef_222 : MvpolyPolyInfPlaceStruct) (ms : IsInfPlaceFinPlaceExistsPred6) : ComplexAnalyticNs108 := by
  intro L κ Λ ι 𝒜 _ _ _ _ _ _ _ n g e D w S lam F r l p q s c h k e0 polynomial_rings_eq_lem_4016 sumProdDef_16 bp f q0 polynomial_rings_eq_lem_3886
  classical
  simp only [mvpoly_poly_eq_lem_994] at f q0 polynomial_rings_eq_lem_3886
  have g1 : 1 ≤ g := by omega
  have n1 : n + 1 ≤ g := (Fintype.card_fin _).ge.trans (le_of_add_le_left h.2.1)
  obtain ⟨U, Λ', _, _, mu, u, j, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := matrixLinearDef_1116 al matrixDef_896 lo (I := Σ a, Fin (r a) ⊕ Fin (l a)) lam (fun i => i.2.elim
    (fun t => ev w (fun l => (lam l : L)) (p i.1 t) / ev w (fun l => (lam l : L)) q) fun k => aeval w (s i.1 k)) c h
    (by simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]; omega) (by
      rintro ⟨a, i | i⟩
      · exact witt_subspace_eq_of_mvpoly_poly_lem_58 al h g1 lam ((bp a).1 i) sumProdDef_16 q0
      simpa only [schemes_curves_eq_lem_1672, map_one, div_one, elim_inr] using witt_subspace_eq_of_mvpoly_poly_lem_58 al h g1 lam (mvpoly_poly_eq_lem_2522 ((bp a).2 i) inl) (mvpoly_poly_eq_lem_512 g.zero_le mvpoly_poly_eq_lem_876) (by simp))
  choose k₀ combinatoricsGraphDef_290 using fun i : {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} =>
    combinatoricsGraphDef_290 ⟨i.1.1, inl i.1.2⟩ e _ (fun k => ⟨_, inr k⟩) e0 (div_ne_zero i.2 q0) (polynomial_rings_eq_lem_3886 _ _)
  have wl : T 163 (T 6 (T (50 * T 8 g) (T 8 g))) ≤ W g := (coeff_abs_eq_zero_lem le_rfl).trans (polynomial_rings_le_lem_1686 g)
  have mvpolyPolyDef_250 : g ≤ T 6 (T (50 * T 8 g) (T 8 g)) := (core_arithmetic_le_lem_3080 8 g).trans ((core_arithmetic_le_lem_3080 _ _).trans (core_arithmetic_le_lem_3080 _ _))
  generalize T 6 (T (50 * T 8 g) (T 8 g)) = G at c1 c2 wl mvpolyPolyDef_250
  have a0 : ∀ j {a}, a ≤ G → Le j (T 0 G) a := fun j _ b => Le.coreArithmeticDef_56 (b.trans (core_arithmetic_le_lem_3080 0 G))
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ {P}, Bounded2 g P → Bounded2 (T 3 G) (ρ P)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m P, ev x m (ρ P) = ev x (m ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun b => mvpoly_poly_eq_lem_512 (mvpolyPolyDef_250.trans (core_arithmetic_le_lem_3080 _ _)) (mvpoly_poly_eq_lem_2522 b _), fun x m P => witt_subspace_eq_of_mvpoly_poly_lem_270 x m _ _ P⟩
  obtain ⟨CoreArithmeticNs3820, absDef_316, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ : ∃ CoreArithmeticNs3820 absDef_316 : Option U → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ β, Bounded2 (T 3 G) (CoreArithmeticNs3820 β) ∧ Bounded2 (T 3 G) (absDef_316 β)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m β, ev x m (CoreArithmeticNs3820 β) = ev (x ∘ S) m (of fun a i => pderiv (inl a) (u β i)).det ∧
        ev x m (absDef_316 β) = ev (x ∘ S) m (∏ i, u β i) := by
    have t := (Fintype.card_fin _).trans_le (n1.trans mvpolyPolyDef_250)
    exact ⟨fun β => rename (Sum.map S id) _, fun β => rename (Sum.map S id) _, fun β => ⟨mvpoly_poly_eq_lem_2522 (mvpoly_poly_eq_lem_512 (tensorLiouvilleDef_134 3 0 ((a0 _ t).mul
      ((Le.mul (Le.abelian_heights_le_lem_14 (a := 2)) (a0 _ le_rfl)).add (a0 _ t)))) (det_prop_of_mvpoly_poly_lem_2 fun a i => (matrixLinearDef_486 _ Unit G G _ 0).2.2.2.2.2.2.2.2.1 (c2 β i) _)) _,
      mvpoly_poly_eq_lem_2522 (mvpoly_poly_eq_lem_512 (tensorLiouvilleDef_134 1 0 ((a0 _ t).mul (a0 _ le_rfl))) (sum_prod_prop_of_mvpoly_poly_lem_4 (c2 β)).2) _⟩, fun x m β => ⟨witt_subspace_eq_of_mvpoly_poly_lem_270 x m _ _ _, witt_subspace_eq_of_mvpoly_poly_lem_270 x m _ _ _⟩⟩
  have a3 : ∀ j {a}, a ≤ G → Le j (T 3 G) a := fun j _ b => Le.coreArithmeticDef_56 (b.trans (core_arithmetic_le_lem_3080 3 G))
  have matrix_linear_le_lem_2088 : ∀ j, Le j (T 3 G) (T 3 G) := fun j => Le.coreArithmeticDef_56 le_rfl
  have matrix_linear_eq_lem_9940 := (a3 0 (show e ≤ G by omega)).mul (matrix_linear_le_lem_2088 0)
  obtain ⟨mkPlacedTensor, mvpolyPolyIdealDef_142, t1, t2, matrix_linear_lt_lem_352⟩ : ∃ (mkPlacedTensor : ∀ a, Option U → Fin (l a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ)
      (mvpolyPolyIdealDef_142 : ∀ a, Option U → Fin (r a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ), (∀ a β k, Bounded2 (T 8 G) (mkPlacedTensor a β k)) ∧
      (∀ a β i, Bounded2 (T 8 G) (mvpolyPolyIdealDef_142 a β i)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m a β i,
        (ev x m (absDef_316 β) ≠ 0 → ev x (m ∘ inl) (p a i) ≠ 0 → ev x m (mvpolyPolyIdealDef_142 a β i) ≠ 0) ∧ ∀ k, ev x m (mkPlacedTensor a β k) / ev x m (mvpolyPolyIdealDef_142 a β i) =
          (ev x m (CoreArithmeticNs3820 β) / ev x m (absDef_316 β)) ^ e * aeval x (s a k) / (ev x (m ∘ inl) (p a i) / ev x (m ∘ inl) q) ^ e :=
    ⟨fun a β k => CoreArithmeticNs3820 β ^ e * rename inl (s a k) * ρ q ^ e, fun a β i => absDef_316 β ^ e * ρ (p a i) ^ e, fun a β k =>
      mvpoly_poly_eq_lem_512 (tensorLiouvilleDef_134 3 3 ((matrix_linear_eq_lem_9940.add (a3 _ mvpolyPolyDef_250)).add matrix_linear_eq_lem_9940.mono)) (polynomial_rings_eq_lem_4014 (polynomial_rings_eq_lem_4014 (polynomial_rings_eq_lem_4458 (mvpolyPolyDef_950 β).1 e) (mvpoly_poly_eq_lem_2522 ((bp a).2 k) _)) (polynomial_rings_eq_lem_4458 (r1 sumProdDef_16) e)),
      fun a β i => mvpoly_poly_eq_lem_512 (tensorLiouvilleDef_134 2 3 (matrix_linear_eq_lem_9940.add matrix_linear_eq_lem_9940)) (polynomial_rings_eq_lem_4014 (polynomial_rings_eq_lem_4458 (mvpolyPolyDef_950 β).2 e) (polynomial_rings_eq_lem_4458 (r1 ((bp a).1 i)) e)), fun x m a β i => by
        simp only [map_mul, map_pow, r2, schemes_curves_eq_lem_1672, div_pow]
        exact ⟨fun y z => mul_ne_zero (pow_ne_zero _ y) (pow_ne_zero _ z), fun k => val_iff_lem_160 _ _ _ _ _⟩⟩
  have core_arithmetic_eq_lem_13294 := fun β => (combinatoricsGraphDef_634 β).2.trans (congrArg₂ (· / ·) (core_arithmetic_eq_lem_9840 w _ β).1 (core_arithmetic_eq_lem_9840 w _ β).2).symm
  have ideal_zmod_eventually_lem := fun β => div_ne_zero_iff.1 ((core_arithmetic_eq_lem_13294 β).symm.trans_ne (combinatoricsGraphDef_634 β).1)
  obtain ⟨matrix_linear_eq_lem_762, h_step_hyp_35780, core_arithmetic_le_lem_1694, y2⟩ : ∃ matrix_linear_eq_lem_762 h_step_hyp_35780 : Fin (n + 1) × Bool → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ,
      (∀ b, Bounded2 (T 8 G) (matrix_linear_eq_lem_762 b) ∧ Bounded2 (T 8 G) (h_step_hyp_35780 b)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m b,
        (x (S b.1) ≠ 0 → ev x m (h_step_hyp_35780 b) ≠ 0) ∧ ev x m (matrix_linear_eq_lem_762 b) / ev x m (h_step_hyp_35780 b) = cond b.2 (x (S b.1)) (x (S b.1))⁻¹ := by
    have a := fun i : κ ⊕ Λ ⊕ Λ' => mvpoly_poly_eq_lem_512 (g1.trans (mvpolyPolyDef_250.trans (core_arithmetic_le_lem_3080 8 _))) (mvpoly_poly_eq_lem_1942 i)
    have b := mvpoly_poly_eq_lem_512 (T 8 G).zero_le (mvpoly_poly_eq_lem_876 (σ := κ ⊕ Λ ⊕ Λ'))
    refine ⟨fun b => cond b.2 (X (inl (S b.1))) 1, fun b => cond b.2 1 (X (inl (S b.1))), ?_, fun x m => ?_⟩ <;>
      rintro ⟨i, _ | _⟩ <;> simp [a, b, witt_subspace_eq_lem_2502]
  have h_le_hyp_6934 : card (Option U) ≤ G := le_of_add_le_left c1
  obtain ⟨artinGaloisDef_144, f1, f2⟩ : ∃ artinGaloisDef_144 : MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, Bounded2 (T 8 G) artinGaloisDef_144 ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m, ev x m artinGaloisDef_144 ≠ 0 ↔
      (ev x (m ∘ inl) (F none) ≠ 0 ∧ ev x (m ∘ inl) q ≠ 0) ∧ ∀ β, ev x m (CoreArithmeticNs3820 β) ≠ 0 ∧ ev x m (absDef_316 β) ≠ 0 :=
    ⟨_, mvpoly_poly_eq_lem_512 (tensorLiouvilleDef_134 3 3 (((matrix_linear_le_lem_2088 _).add (matrix_linear_le_lem_2088 _)).add ((a3 _ h_le_hyp_6934).mul ((matrix_linear_le_lem_2088 _).add (matrix_linear_le_lem_2088 _)))))
      (polynomial_rings_eq_lem_4014 (polynomial_rings_eq_lem_4014 (r1 (polynomial_rings_eq_lem_4016 none)) (r1 sumProdDef_16)) (sum_prod_prop_of_mvpoly_poly_lem_4 fun β => polynomial_rings_eq_lem_4014 (mvpolyPolyDef_950 β).1 (mvpolyPolyDef_950 β).2).2), fun x m => by
        simp only [map_mul, map_prod, r2, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]⟩
  obtain ⟨P0, p1, p2⟩ : ∃ P0 : (Σ a, Fin (r a)) → MvPolynomial (κ ⊕ Λ) ℤ, (∀ i, Bounded2 g (P0 i) ∧
      ev w (fun l => (lam l : L)) (P0 i) = 0) ∧ ∀ a i, ev w (fun l => (lam l : L)) (p a i) = 0 → P0 ⟨a, i⟩ = p a i := by
    refine ⟨fun i => if ev w (fun l => (lam l : L)) (p i.1 i.2) = 0 then p i.1 i.2 else 0, fun i => ?_, fun a i z => ite_eq_left z⟩
    beta_reduce
    split_ifs with z
    exacts [⟨(bp _).1 _, z⟩, ⟨mvpoly_poly_eq_lem_1076, map_zero _⟩]
  have h_cont_mem_hyp_6 : card (Λ ⊕ Λ') ≤ G + G := by rw [Fintype.card_sum]; omega
  obtain ⟨E₀, _, _, m₀, N, ⟨d0, dl, N', n0, n', s1⟩, MatrixLinearNs996, WittSubspaceWeightNs10, s2, witt_subspace_eq_lem_2272⟩ := witt_subspace_prop_of_mvpoly_poly_lem_278 al matrixDef_896 sp (g := T 8 G) (ι := ι ⊕ Σ a, Fin (r a))
    (C := {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} × Option (Fin (n + 1) × Bool))
    (Z := fun c => Option (Option U × Fin (l c.1.1.1))) S (Sum.elim lam mu) (fun a => a.elim artinGaloisDef_144 fun a =>
      ρ (a.elim (fun a => F (some a)) P0)) (fun _ => none) (fun c z => z.elim (c.2.elim (mkPlacedTensor _ none (k₀ c.1)) matrix_linear_eq_lem_762) fun z => mkPlacedTensor _ z.1 z.2)
    (fun c z => z.elim (c.2.elim (mvpolyPolyIdealDef_142 _ none c.1.1.2) h_step_hyp_35780) fun z => mvpolyPolyIdealDef_142 _ z.1 c.1.1.2)
    (mvpoly_poly_ne_zero_lem_304 h (mvpolyPolyDef_250.trans (core_arithmetic_le_lem_3080 _ _))) (g1.trans (mvpolyPolyDef_250.trans (core_arithmetic_le_lem_3080 _ _))) (h_cont_mem_hyp_6.trans (tensorLiouvilleDef_134 1 0 ((a0 _ le_rfl).add (a0 _ le_rfl)))) (by
      rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      refine tensorLiouvilleDef_134 3 0 ((a0 _ ((Fintype.card_subtype_le _).trans ?_)).mul (((a0 _ (n1.trans mvpolyPolyDef_250)).mul Le.abelian_heights_le_lem_14).add Le.abelian_heights_le_lem_14))
      simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib] at k ⊢
      omega) (fun c => by
      have := Finset.single_le_sum (f := fun a => r a + l a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c.1.1.1)
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
      exact tensorLiouvilleDef_134 2 0 (((a0 _ h_le_hyp_6934).mul (a0 _ (by omega))).add Le.abelian_heights_le_lem_14)) (by
      rintro (_ | a | i)
      exacts [f1, mvpoly_poly_eq_lem_512 (core_arithmetic_le_lem_1264 le_rfl) (r1 (polynomial_rings_eq_lem_4016 (some a))), mvpoly_poly_eq_lem_512 (core_arithmetic_le_lem_1264 le_rfl) (r1 (p1 i).1)]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim, t1, t2, core_arithmetic_le_lem_1694, and_self]) (by
      rintro (_ | a | i) <;> simp only [Option.elim, elim_inl, elim_inr, r2]
      exacts [iff_of_false ((f2 _ _).2 ⟨⟨fun z => (f none).1 z rfl, q0⟩, ideal_zmod_eventually_lem⟩) (· rfl), iff_of_true ((f (some a)).2 nofun) nofun,
        iff_of_true (p1 i).2 nofun]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim]
      exacts [(matrix_linear_lt_lem_352 _ _ _ _ _).1 (ideal_zmod_eventually_lem _).2 i.2, (matrix_linear_lt_lem_352 _ _ _ _ _).1 (ideal_zmod_eventually_lem _).2 i.2, (y2 _ _ b).1 (h.1.ne_zero b.1),
        (matrix_linear_lt_lem_352 _ _ _ _ _).1 (ideal_zmod_eventually_lem _).2 i.2]) (by
      rintro ⟨i, b⟩ O o z
      have := combinatoricsGraphDef_290 i O o fun β k => by
        have := z (some (β, k))
        simp only [Option.elim, (matrix_linear_lt_lem_352 w _ _ _ _).2, ← core_arithmetic_eq_lem_13294] at this
        exact this
      rcases b with _ | ⟨b, _ | _⟩ <;> simp only [Option.elim, (matrix_linear_lt_lem_352 w _ _ _ _).2, ← core_arithmetic_eq_lem_13294, (y2 w _ _).2, cond, map_inv₀, this.2, inv_one]
      exact this.1)
  clear combinatoricsGraphDef_634 combinatoricsGraphDef_290 core_arithmetic_eq_lem_13294 ideal_zmod_eventually_lem t1 t2 mvpolyPolyDef_950 r1
  have τ : E₀ →+* ArtinGaloisStruct462 := (IsAlgClosed.lift : E₀ →ₐ[ℚ] ArtinGaloisStruct462)
  refine ⟨τ ∘ m₀ ∘ inl, fun x y a => (r2 x (τ ∘ m₀) _).symm.trans (s2 _ τ x y (inl a)), fun K x H Δ abelianHeightsDef_568 H1 y z hx => ?_⟩
  have H0 := zero_le_one.trans H1
  have D1 : 1 ≤ Δ := (le_add_of_le_of_nonneg (Nat.one_le_cast.2 Module.finrank_pos)
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K.F)))).trans abelianHeightsDef_568
  have CoreArithmeticNs646 := zero_le_one.trans D1
  obtain ⟨E, _, _, σ, h_step_hyp_32544, ξ, rfl, x1, lE⟩ : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (σ : E →+* ArtinGaloisStruct462) (h_step_hyp_32544 : E₀ →+* E) (ξ : κ → E),
      τ = σ.comp h_step_hyp_32544 ∧ (∀ i, σ (ξ i) = algebraMap K.F ArtinGaloisStruct462 (x i)) ∧
        Module.finrank ℚ E + ArtinGaloisNs2890.discrLogAbsDef_2 E ≤ (T 2 (T 120 (T 8 G)) : ℕ) * Δ :=
    let ⟨E, a, b, c⟩ := core_arithmetic_eq_lem_10620 E₀ τ K _ Δ d0 dl abelianHeightsDef_568
    ⟨E.F, inferInstance, inferInstance, algebraMap E.F ArtinGaloisStruct462, τ.codRestrict E.F a, fun i => ⟨x i, b (x i).2⟩, rfl, fun _ => rfl, c⟩
  have core_arithmetic_le_lem_5742 : ∀ [Algebra ℤ K.F] (P : MvPolynomial κ ℤ), σ (aeval ξ P) = algebraMap K.F ArtinGaloisStruct462 (aeval x P) := fun P => by rw [abelian_heights_eq_of_mvpoly_poly_lem_10, abelian_heights_eq_of_mvpoly_poly_lem_10, _root_.funext x1]
  have core_arithmetic_le_lem_2382 : ∀ {ι : Type} [Fintype ι] (a : ι → K.F) (b : ι → E), (∀ i, σ (b i) = algebraMap K.F ArtinGaloisStruct462 (a i)) → ArtinGaloisNs2890.logHeightFinrankDef_2 a = ArtinGaloisNs2890.logHeightFinrankDef_2 b := fun a b h =>
    (PolynomialRingsNs1172.C.MatrixLinearNs2398.matrix_linear_exists_lem_724 _ a).symm.trans ((congrArg affineHeight (_root_.funext h).symm).trans (PolynomialRingsNs1172.C.MatrixLinearNs2398.matrix_linear_exists_lem_724 σ b))
  replace s1 := fun l => up h_step_hyp_32544 (s1 l)
  replace s2 := s2 E h_step_hyp_32544
  replace witt_subspace_eq_lem_2272 := witt_subspace_eq_lem_2272 E h_step_hyp_32544
  obtain ⟨m, hm⟩ : ∃ m, h_step_hyp_32544 ∘ m₀ = m := ⟨_, rfl⟩
  replace s1 : ∀ l, IsIntegral ℤ (N' * m l) ∧ ∀ v : InfinitePlace E, v (m l) ≤ N' := hm ▸ s1
  have matrixLinearDef_510 : ∀ l, (minpoly ℚ (m l)).natDegree ≤ T 120 (T 8 G) := fun l => by
    rw [← hm]
    exact (congrArg Polynomial.natDegree (minpoly.algHom_eq h_step_hyp_32544.toRatAlgHom h_step_hyp_32544.injective (m₀ l))).trans_le ((minpoly.natDegree_le _).trans d0)
  rw [hm] at s2 witt_subspace_eq_lem_2272
  have core_arithmetic_le_lem_5916 : ∀ P, aeval (Sum.elim (fun i => (x i : ArtinGaloisStruct462)) (σ.comp h_step_hyp_32544 ∘ m₀ ∘ inl)) P = σ (ev ξ (m ∘ inl) P) := fun P => ((witt_subspace_eq_of_mvpoly_poly_lem_124 σ _ _ P).trans
    (by rw [show σ ∘ ξ = fun i => (x i : ArtinGaloisStruct462) from _root_.funext x1, ← hm]; rfl)).symm
  have core_arithmetic_le_lem_306 : ∀ i, ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, ξ i] ≤ H := fun i => (core_arithmetic_le_lem_2382 _ _ (Fin.forall_fin_two.2 ⟨(map_one σ).trans (map_one _).symm, x1 i⟩)).ge.trans (hx i)
  replace y : Specialises w ξ := fun P v => (map_eq_zero σ).1 ((@core_arithmetic_le_lem_5742 (_) P).trans ((congrArg _ (y P v)).trans (map_zero _)))
  replace z : ¬Exceptional (W g) (ξ ∘ S) := fun ⟨P, a, b, v⟩ => z ⟨P, a, b, (map_eq_zero (algebraMap K.F ArtinGaloisStruct462)).1 (by
    rw [← aeval_rename, ← @core_arithmetic_le_lem_5742 (_), aeval_rename, v, map_zero])⟩
  have l1 : T 120 (T 8 G) ≤ T 129 G := coeff_abs_eq_zero_lem le_rfl
  obtain ⟨v0, v1⟩ := witt_subspace_eq_lem_2272 ξ y fun v => z (witt_subspace_le_lem_228 v ((core_arithmetic_le_lem_1264 l1).trans wl))
  replace v0 := (f2 ξ m).1 v0
  refine ⟨by rw [core_arithmetic_le_lem_5916]; exact (map_ne_zero σ).2 v0.1.1, fun a β hβ => ?_⟩
  rw [_root_.funext fun i => core_arithmetic_le_lem_5916 (p a i), show affineHeight (fun i => σ (ev ξ (m ∘ inl) (p a i))) = ArtinGaloisNs2890.logHeightFinrankDef_2 fun i =>
    ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q from (PolynomialRingsNs1172.C.MatrixLinearNs2398.matrix_linear_exists_lem_724 σ fun i => ev ξ (m ∘ inl) (p a i)).trans
      ((ArtinGaloisNs2890.log_height_eq_lem_22 _ (inv_ne_zero v0.1.2)).symm.trans (congrArg _ (_root_.funext fun i => (div_eq_inv_mul _ _).symm))),
    core_arithmetic_le_lem_2382 (fun k => aeval x (s a k)) (fun k => aeval ξ (s a k)) fun k => core_arithmetic_le_lem_5742 (s a k)]
  have u0 : ∀ β i, ev (ξ ∘ S) m (u β i) ≠ 0 := fun β i => Finset.prod_ne_zero_iff.1
    (((core_arithmetic_eq_lem_9840 ξ m β).2.trans (map_prod _ _ _)).symm.trans_ne (v0.2 β).2) i (Finset.mem_univ i)
  have u1 : ∀ i, ev (ξ ∘ S) m (u none i) = ξ (S i) := fun i => by rw [matrix_linear_eq_lem_12938]; exact witt_subspace_eq_lem_2502 _ _ _
  replace v1 := fun i (γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q ≠ 0) b => v1 (⟨⟨a, i⟩, fun t => (div_ne_zero_iff.1 γ).1 (by
      rw [← p2 a i t, ← r2]; exact s2 ξ y (inr ⟨a, i⟩))⟩, b) (by
    have := fun β => (matrix_linear_lt_lem_352 ξ m a β i).1 (v0.2 β).2 (div_ne_zero_iff.1 γ).1
    rcases b with _ | b <;> rintro (_ | z)
    exacts [this none, this z.1, (y2 ξ m b).1 ((u1 _).symm.trans_ne (u0 _ _)), this z.1])
  simp only [Option.forall, Prod.forall, Bool.forall_bool, Option.elim, cond, (matrix_linear_lt_lem_352 ξ m a _ _).2, (y2 ξ m _).2, ← u1] at v1
  have ci := fun i γ (P : InfinitePlace E) => witt_subspace_exists_of_inf_place_lem_2 γ P MatrixLinearNs996 (j := fun β => ev ξ m (CoreArithmeticNs3820 β) / ev ξ m (absDef_316 β))
    (s := fun k => aeval ξ (s a k)) fun t => (v1 i γ).1.1 P ⟨t _ _, t _, fun _ => t _⟩
  by_cases γ : (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) = 0
  · rw [γ, ArtinGaloisNs2890.log_height_eq_zero_lem_14, mul_zero]
    exact add_nonneg (ArtinGaloisNs2890.log_height_ne_zero_lem_4 _) (by positivity)
  obtain ⟨k, linear_recurrence_eq_lem_476⟩ : ∃ k, aeval ξ (s a k) ≠ 0 := by
    obtain ⟨i, γ⟩ := Function.ne_iff.1 γ
    obtain ⟨_, k, t⟩ := ci i γ (Classical.arbitrary _)
    exact ⟨k, fun z => (pow_pos (InfinitePlace.pos_iff.2 γ) e).not_ge (by rwa [z, map_zero, mul_zero, mul_zero] at t)⟩
  have J := fun β => div_ne_zero (v0.2 β).1 (v0.2 β).2
  refine (ms E _ _ β _ _ (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) (fun k => aeval ξ (s a k)) (fun i => ξ i)
    (fun β => ev ξ m (CoreArithmeticNs3820 β) / ev ξ m (absDef_316 β)) (fun β i => ev (ξ ∘ S) m (u β i)) e N _ e0 MatrixLinearNs996 (Function.ne_iff.2 ⟨k, linear_recurrence_eq_lem_476⟩)
    (fun β => ⟨J β, u0 β⟩) (fun P i => ?_) (fun P i => ?_) (fun P t => ?_) (matrixMatrixDef_222 E _ _ _ (T 130 G) m (ξ ∘ S) u H _ N'
      (le_trans (b := G + G + (G + G)) (by omega) (tensorLiouvilleDef_134 2 0 (((a0 _ le_rfl).add (a0 _ le_rfl)).add
        ((a0 _ le_rfl).add (a0 _ le_rfl))))) lE (fun l => core_arithmetic_le_lem_1264 ((matrixLinearDef_510 l).trans l1)) n0
      (core_arithmetic_le_lem_1264 (n'.trans l1)) s1 (fun β i => mvpoly_poly_eq_lem_512 (core_arithmetic_le_lem_3080 _ _) (c2 β i)) H0 (fun i => core_arithmetic_le_lem_306 _) (fun v => z (witt_subspace_le_lem_228 v ((coeff_abs_eq_zero_lem le_rfl).trans wl))) _ _ (fun _ _ => rfl) fun β =>
        ⟨J β, (congrArg₂ (· / ·) (core_arithmetic_eq_lem_9840 ξ m β).1 (core_arithmetic_eq_lem_9840 ξ m β).2).trans (det_prod_eq_lem_4 (ev (ξ ∘ S) m) _ _).symm⟩)).trans ?_
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne']; positivity⟩
    exact ci i γ P
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · have := mul_pos (pow_pos (FinitePlace.pos_iff (w := P).2 (J none)) e) (FinitePlace.pos_iff (w := P).2 linear_recurrence_eq_lem_476)
      exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne', mul_zero]; exact ⟨this.le, fun _ => .inr this⟩⟩
    exact witt_subspace_exists_of_fin_place_lem_8 γ P fun t => ⟨(v1 i γ).1.2 P ⟨t _ _, t _, fun _ => t _⟩, fun b => ⟨fun z => ((v1 i γ).2 b).2.2 P ⟨z, t _, fun _ => t _⟩,
      fun z => ((v1 i γ).2 b).1.2 P ⟨z, t _, fun _ => t _⟩⟩⟩
  · have : Nonempty (Fin (l a)) := ⟨k⟩
    obtain ⟨O, o⟩ := MatrixLinearSysNs.prime_spectrum_ideal_prop_lem σ (ArtinGaloisNs2824 P)
    obtain ⟨η, b⟩ := hβ (O.comap (algebraMap K.F ArtinGaloisStruct462)) fun i b => ValuationSubring.mem_comap.2 (by
      rw [← x1]; exact (SetLike.ext_iff.1 o (ξ i)).2 (t ⟨i, b⟩))
    exact ⟨_, witt_subspace_eq_of_fin_place_val_lem_2 P o (fun k => core_arithmetic_le_lem_5742 (s a k)) (core_arithmetic_le_lem_5742 η) b⟩
  have mvpoly_poly_eq_lem_1986 := Finset.sum_le_card_nsmul Finset.univ _ H fun (i : β) _ => core_arithmetic_le_lem_306 i
  have polynomial_rings_eq_lem_4406 : T 30 (T 130 G) * T 2 (T 120 (T 8 G)) + 3 * N ≤ W g := (tensorLiouvilleDef_134 2 161 (((Le.coreArithmeticDef_56 (coeff_abs_eq_zero_lem le_rfl)).mul (Le.coreArithmeticDef_56 (coeff_abs_eq_zero_lem l1))).add
    (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_1264 (WittSubspaceWeightNs10.trans l1)))))).trans wl
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at mvpoly_poly_eq_lem_1986
  rw [max_eq_left (by positivity)]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ e.cast_nonneg) _
  have polynomial_rings_eq_lem_3516 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 polynomial_rings_eq_lem_4406) CoreArithmeticNs646
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at polynomial_rings_eq_lem_3516
  linarith only [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516, le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) N) D1]

end
end CoreArithmeticNs1970.WittSubspaceNs178
