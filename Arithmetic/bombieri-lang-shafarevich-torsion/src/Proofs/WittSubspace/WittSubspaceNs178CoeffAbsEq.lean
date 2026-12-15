import Proofs.WittSubspace.MatrixLinearNs2554ComplexAnalyticNs58
import Proofs.WittSubspace.WittSubspaceNs178AbelianHeightsEq
import Proofs.PolynomialRings.PolynomialRingsNs568MvpolyPolyEq

set_option autoImplicit false
namespace MatrixLinearNs2554.WittSubspaceNs178
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs Matrix MatrixLinearNs2160 PolynomialRingsNs1172 PolynomialRingsNs1172.C.PolynomialRingsNs568 Arithmetic2.V.EffectiveForm NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] PolynomialRingsNs1172.absDef_436
variable {L τ κ Λ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g : ℕ} {y : τ → L} {w : κ → L}

theorem coeff_abs_eq_zero_lem {j k n x y : ℕ} (h : y ≤ T k x) (e : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := core_arithmetic_le_lem_1264 (core_arithmetic_le_lem_6424 h) e le_rfl
theorem witt_subspace_le_lem_228 {σ F : Type} [CommRing F] {t : σ → F} {g' : ℕ} (h : Exceptional g t) (l : g ≤ g') : Exceptional g' t :=
  h.imp fun _ u => ⟨u.1, mvpoly_poly_eq_lem_512 l u.2.1, u.2.2⟩
theorem mvpoly_poly_ne_zero_lem_304 {g' : ℕ} (h : B.ConvexMeasureNs1988 g y w) (l : g ≤ g') : B.ConvexMeasureNs1988 g' y w := ⟨h.1, h.2.1.trans l, fun i => witt_subspace_le_lem_228 (h.2.2 i) l⟩
theorem witt_subspace_eq_of_mvpoly_poly_lem_58 (al : ArtinGaloisStruct436) (h : B.ConvexMeasureNs1988 g y w) (g1 : 1 ≤ g) (lam : Λ → ℚ) {n m : MvPolynomial (κ ⊕ Λ) ℤ} (a : Bounded2 g n)
    (b : Bounded2 g m) (z : ev w (fun l => (lam l : L)) m ≠ 0) :
    ComplexAnalyticNs58 ℚ (T 8 g) y (ev w (fun l => (lam l : L)) n / ev w (fun l => (lam l : L)) m) := by
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 w lam a.1 b.1 z
  exact (al ℚ L τ κ g y w ⟨h.1, h.2.1, fun l => (h.2.2 l).elim fun H u => toq u.1 u.2.1.1 u.2.2⟩).1 P _ (p1.trans g1) p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512
theorem witt_subspace_eq_of_mvpoly_poly_lem_278 {σ υ : Type} [Fintype σ] [DecidableEq σ] {d : ℕ} {o : σ} {c : (σ → Fin (d + 1)) → υ} {n m : σ → MvPolynomial υ ℤ}
    (a : ∀ l, Bounded2 g (n l)) (b : ∀ l, Bounded2 g (m l)) (s : card σ ≤ g) :
    Bounded2 (g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1) (matrix_linear_le_lem_368 o (fun μ => X (c μ)) n m) :=
  polynomial_rings_eq_lem_5084 (polynomial_rings_eq_lem_4014 (a o) (mvpoly_poly_eq_lem_512 (Nat.add_le_add_left (by simpa using Nat.pow_le_pow_right d.succ_pos s) _) (sum_prod_prop_of_mvpoly_poly_lem_4 fun μ =>
    polynomial_rings_eq_lem_4014 (mvpoly_poly_eq_lem_1942 _) (mvpoly_poly_eq_lem_512 (Nat.mul_le_mul_right _ s) (sum_prod_prop_of_mvpoly_poly_lem_4 fun l => polynomial_rings_eq_lem_4014 (mvpoly_poly_eq_lem_512 (Nat.mul_le_mul_right _ (μ l).is_le) (polynomial_rings_eq_lem_4458 (a l) _))
      (mvpoly_poly_eq_lem_512 (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (polynomial_rings_eq_lem_4458 (b l) _))).2)).1)) (polynomial_rings_eq_lem_4014 (b o) (mvpoly_poly_eq_lem_512
        ((Nat.mul_le_mul s (Nat.le_add_right _ (d * g))).trans (by omega)) (sum_prod_prop_of_mvpoly_poly_lem_4 fun l => polynomial_rings_eq_lem_4458 (b l) d).2))

theorem witt_subspace_prop_of_mvpoly_poly_lem_168 (al : ArtinGaloisStruct436) (matrixDef_896 : MvpolyPolyCoeffStruct26) (sp : IsPolynomialRingsExistsPred454) [Fintype Λ] {ι C : Type} [Finite ι] [Fintype C] {Z : C → Type} [∀ c, Fintype (Z c)]
    (S : τ → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (o : ∀ c, Z c) (n m : ∀ c, Z c → MvPolynomial (κ ⊕ Λ) ℤ)
    (h : B.ConvexMeasureNs1988 g (w ∘ S) w) (g1 : 1 ≤ g) (c1 : card Λ ≤ g) (c2 : card C ≤ g) (matrix_linear_eq_lem_12938 : ∀ c, card (Z c) ≤ g) (mvpoly_poly_eq_lem_1986 : ∀ a, Bounded2 g (F a))
    (polynomial_rings_eq_lem_4406 : ∀ c l, Bounded2 g (n c l) ∧ Bounded2 g (m c l)) (f : ∀ a, ev w (fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none)
    (m0 : ∀ c l, ev w (fun l => (lam l : L)) (m c l) ≠ 0) (v : ∀ c O, Over ℚ O →
      (∀ l, ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l) ∈ O) →
        O.valuation (ev w (fun l => (lam l : L)) (n c (o c)) / ev w (fun l => (lam l : L)) (m c (o c))) = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E) (N : ℕ), CoreArithmeticNs930 (T 120 g) mu ∧ 0 < N ∧ N ≤ T 120 g ∧
      (∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), Specialises w x → ∀ a, ev x (j ∘ mu) (F (some a)) = 0) ∧
      ∀ x : κ → E, Specialises w x → ¬Exceptional (T 120 g) (x ∘ S) → ev x mu (F none) ≠ 0 ∧ ∀ c, (∀ l, ev x mu (m c l) ≠ 0) →
        (∀ p : InfinitePlace E, (∀ l, p (ev x mu (n c l) / ev x mu (m c l)) ≤ 1) →
          1 ≤ N * p (ev x mu (n c (o c)) / ev x mu (m c (o c)))) ∧ ∀ p : FinitePlace E,
            (∀ l, p (ev x mu (n c l) / ev x mu (m c l)) ≤ 1) → p N ≤ p (ev x mu (n c (o c)) / ev x mu (m c (o c))) := by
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
    fun Ω _ j x e => (u Ω j x e).1.1, fun x e z => ⟨fun i => z (witt_subspace_le_lem_228 ((u E (.id E) x e).2 i) l'), fun c i => ?_⟩⟩
  have := (k E x mu c i).1 ((u E (.id E) x e).1.2 c)
  exact ⟨fun p b => core_arithmetic_le_lem_60 p (fun μ => (witt_subspace_le_lem_560 _).2 p) b this (Nat.pow_le_pow_right d.succ_pos (matrix_linear_eq_lem_12938 c)),
    fun p b => witt_subspace_le_of_fin_place_lem_126 p (fun μ => (witt_subspace_le_lem_560 _).1) b this _⟩

end
end MatrixLinearNs2554.WittSubspaceNs178
