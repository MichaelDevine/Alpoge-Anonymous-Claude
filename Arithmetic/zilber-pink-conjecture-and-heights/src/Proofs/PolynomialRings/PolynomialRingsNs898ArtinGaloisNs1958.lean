import Proofs.MatrixLinear.MCardStruct150
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe
import Proofs.CoreArithmetic.ArtinGaloisNs1208ArtinGaloisEq
import Proofs.SchemesCurves.TCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.PolynomialRingsNs898
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832 Matrix MvPolynomial PolynomialRingsNs274
attribute [local irreducible] tensorPower
variable {R R' : ℕ} {V V' : ValuationSubring ℂ} {κ ι : Type}
section
variable {α β γ : Type} [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℂ β] [MatrixLinearNs44 ℂ γ] {a a' : α}
def ArtinGaloisNs1958 (V : ValuationSubring ℂ) (a : α) (V' : ValuationSubring ℂ) (a' : α) : Prop := ∀ i j : Option (MatrixLinearNs44.ι ℂ α),
  V.valuation (i.elim 1 (MatrixLinearNs44.e a)) ≤ V.valuation (j.elim 1 (MatrixLinearNs44.e a)) ↔ V'.valuation (i.elim 1 (MatrixLinearNs44.e a')) ≤ V'.valuation (j.elim 1 (MatrixLinearNs44.e a'))
def CoreArithmeticNs3006 (χ : Finset (κ →₀ ℕ)) (V : ValuationSubring ℂ) (w : κ → ℂ) : Prop := (∀ i, V.valuation (w i) ≤ V.valuation 1) ∧
  ∃ c ∈ χ, ∀ i ∈ c.support, V.valuation 1 ≤ V.valuation (w i)
theorem ArtinGaloisNs1958.poly_coeff_mem_of_mvpoly_lem (h : ArtinGaloisNs1958 V a V' a') (χ : Finset (κ →₀ ℕ)) (k : κ → MatrixLinearNs44.ι ℂ α) : CoreArithmeticNs3006 χ V (MatrixLinearNs44.e a ∘ k) ↔ CoreArithmeticNs3006 χ V' (MatrixLinearNs44.e a' ∘ k) :=
  (forall_congr' fun i => h (some (k i)) none).and (exists_congr fun _ => and_congr_right' (forall₂_congr fun i _ => h none (some (k i))))
theorem mvpoly_poly_eq_lem_4 (b : ContainsSpecialLinear R) (c : diff_deriv_eq_lem ℂ α ≤ R) {G : α → Prop} (g : IsArtinGaloisEqPred1512 R G) {Φ : ValuationSubring ℂ → α → Prop}
    (φ : ∀ V a V' a', ArtinGaloisNs1958 V a V' a' → Φ V a → Φ V' a') (h : IsPrimeValExistsPred4 fun _ V => ∀ a, G a → Φ V a) : Ab (A 2 R) fun _ V => ∀ a, G a → Φ V a := by
  have l := matrix_linear_le_lem_576 1 R
  have b' : 65536 ≤ R := b
  refine K.CoreArithmeticNs186.matrix_linear_ne_zero_lem_16 _ (fun V _ => ∀ a, G a → Φ V a) (b'.trans (matrix_linear_le_lem_576 2 R)) (fun w _ w' _ e s a' u => ?_) fun n => ?_
  · obtain ⟨a, e⟩ := K.CoreArithmeticNs186.val_ne_lem_12 Unit α (A 1 R) (b'.trans l) (Nat.zero_le _) (c.trans l) w' () w () (fun P Q p q => (e P Q p q).symm) a'
    replace e : Eqv IsMvpolyPolyValNePred (A 1 R) w' a' w a := matrix_linear_prop_lem_2128 (a := ((), a')) (a' := ((), a)) e
    have k : ∀ i : Option (MatrixLinearNs44.ι ℂ α), PolynomialRingsNs8 (A 1 R) (i.elim (C ((1 : ℤ) : ℂ)) X : MvPolynomial _ ℂ) ∧
        ∀ a : α, PureShimuraBounds.ev a (i.elim (C ((1 : ℤ) : ℂ)) X) = i.elim 1 (MatrixLinearNs44.e a) := by
      rintro (_ | i)
      exacts [⟨mvpoly_poly_le_lem_318 (polynomial_rings_le_of_abs_lem_8 (abs_le.2 ⟨by omega, by omega⟩) (by omega)), fun _ => by simp [PureShimuraBounds.ev]⟩, ⟨mvpoly_poly_eq_lem_2430 (by omega) i, fun _ => eval_X _⟩]
    refine φ _ a _ a' (fun i j => ?_) (s a (g () a' () a (fun P Q p q => ?_) u))
    · rw [← (k i).2, ← (k i).2, ← (k j).2, ← (k j).2]; exact (e _ _ (k i).1 (k j).1).symm
    · simpa [IsMvpolyPolyValNePred, artinGaloisDef_1422, PureShimuraBounds.ev, sub_eq_zero] using e _ _ (polynomial_rings_eq_lem_1320 (PolynomialRingsNs1080.mvpoly_poly_le_lem_288 p q (by omega)) (mvpoly_poly_le_lem_174 b)) (mvpoly_poly_le_lem_318 (polynomial_rings_le_lem_102 (by omega)))
  obtain ⟨N, o, h⟩ := h
  obtain ⟨p, u, v⟩ := Nat.exists_infinite_primes (n + N + 1)
  have := (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 v.ne_zero)).2 (Nat.prime_iff_prime_int.1 v)
  obtain ⟨W, w⟩ := TensorLiouvilleNs16.T.norm_iff_lem (Int.castRingHom ℂ).injective_int (.span {(p : ℤ)})
  replace w : W.valuation p < 1 := by simpa using (w p).2.2 (Ideal.mem_span_singleton_self _)
  exact ⟨p, v, by omega, W, w, h p v (Nat.not_dvd_of_pos_of_lt o (by omega)) W w⟩
theorem matrix_linear_eq_lem_7370 {b : β} (h : ArtinGaloisNs2632 ℂ R a b) (l : R ≤ R') : ArtinGaloisNs2632 ℂ R' a b := fun j => (h j).imp fun _ h => ⟨polynomial_rings_eq_lem_1320 h.1 l, h.2⟩
theorem polynomial_rings_eq_lem_1732 {b : β} {c : γ} (h : ArtinGaloisNs2632 ℂ R b c) : ArtinGaloisNs2632 ℂ R (a, b) c := fun j => by
  obtain ⟨P, p, q, t, u⟩ := h j
  have e : ∀ t : ℂ, PureShimuraBounds.ev ((a, b), t) (rename (Sum.map .inr id) P) = PureShimuraBounds.ev (b, t) P := fun t =>
    (eval_rename _ _ P).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  exact ⟨_, artin_galois_prop_of_mvpoly_poly_lem_46 (Sum.inr_injective.sumMap Function.injective_id) p, (e _).trans q, t, (e t).trans_ne u⟩
theorem ideal_prime_card_le_lem [Fintype κ] : diff_deriv_eq_lem ℂ (κ → ℂ) = Fintype.card κ := (Fintype.card_prod κ Unit).trans (by simp)
theorem matrix_linear_le_lem_1868 [Fintype κ] [Fintype ι] (p : Fintype.card κ ≤ R) (q : Fintype.card ι ≤ R) : diff_deriv_eq_lem ℂ ((κ → ℂ) × (ι → ℂ)) ≤ A 1 R :=
  (Fintype.card_sum.trans_le (add_le_add (ideal_prime_card_le_lem.trans_le p) (ideal_prime_card_le_lem.trans_le q))).trans
    (le_trans (by omega) ((PolynomialRingsNs1080.polynomial_rings_le_lem_12 le_rfl).trans (ack_le_ack (by omega) (le_refl R))))
end
theorem polynomial_rings_le_lem_1060 {P} (h : Ab R P) (l : R ≤ R') : Ab R' P := fun p a b => h p a (l.trans_lt b)
variable {T T₁ : CombinatoricsGraphNs618} {m m' : T.MatrixLinearNs1644} {f : T.R} {x : T.X}
theorem polynomial_rings_le_lem_500 (h : MatrixLinearNs14 m R) (l : R ≤ R') : MatrixLinearNs14 m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, fun _ _ _ _ e => h.2.2.2.2.2 _ _ _ _ (PolynomialRingsNs1080.abs_le_lem_1372 e l)⟩
theorem polynomial_rings_eq_lem_4984 (h : PolynomialRingsNs90 m R f) (l : R ≤ R') : PolynomialRingsNs90 m R' f :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).imp fun _ k => ⟨polynomial_rings_eq_lem_1320 k.1 l, k.2⟩, h.2.2.2⟩
theorem supp_val_iff_lem : m.ArtinGaloisNs1088 V x ↔ CoreArithmeticNs3006 m.χ V (polynomial_rings_eq_lem_4492 m x) := by
  simp only [CoreArithmeticNs3006, map_one, MatrixLinearNs1644.ArtinGaloisNs1088, ← V.valuation_le_one_iff]
  refine and_congr_right fun h => exists_congr fun c => and_congr_right' ?_
  simp only [MatrixLinearNs1644.prod_eq_lem_2, Finsupp.prod, map_prod, map_pow]
  exact (Finset.prod_eq_one_iff_of_le_one' fun i _ => pow_le_one₀ zero_le' (h i)).trans (forall₂_congr fun i a =>
    (pow_eq_one_iff_of_nonneg zero_le' (Finsupp.mem_support_iff.1 a)).trans (h i).ge_iff_eq.symm)
theorem polynomial_rings_mem_lem_564 {m₁ : T₁.MatrixLinearNs1644} (φ : T.R →ₐ[AlgebraicNumbers] T₁.R) (a : ∀ i, φ (m.z i) ∈ m₁.B V ⊥) (h : f ∈ m.B V ⊥) : φ f ∈ m₁.B V ⊥ :=
  have k : ∀ f ∈ m.A V ⊤, φ f ∈ m₁.B V ⊥ := m.core_arithmetic_le_lem_2526 (S := (m₁.B V ⊥).comap (φ : T.R →+* T₁.R))
    (fun c h => show φ _ ∈ m₁.B V ⊥ from φ.commutes c ▸ m₁.artin_galois_le_lem_568 bot_le (m₁.matrix_linear_mem_lem_932 h)) a
  m₁.val_exists_lem_148.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, isIntegral_trans (A := integralClosure (m₁.A V ⊤) T₁.R) _
    ((m.val_exists_lem_148.1 h).2.map_of_comp_eq (((φ : T.R →+* T₁.R).comp (m.A V ⊤).subtype).codRestrict _ fun b => (m₁.val_exists_lem_148.1 (k _ b.2)).2)
      (φ : T.R →+* T₁.R) rfl)⟩
theorem core_arithmetic_le_lem_14 (g : T.G) (f : T.R) : T.ρ g (T.ρ g⁻¹ f) = f := by rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
theorem matrixLinearDef_252 (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [← T.matrix_linear_eq_lem_3452 g, core_arithmetic_le_lem_14]
theorem convex_measure_eq_lem_120 (m : T.MatrixLinearNs1644) (f : T.R) (x : T.X) : {b | ∃ y, polynomial_rings_eq_lem_4492 m y = polynomial_rings_eq_lem_4492 m x ∧ T.ev y f = b}.Finite := by
  obtain ⟨P, a, b, c⟩ := m.coeff_tot_deg_le_of_abs_lem f
  refine (Polynomial.finite_setOf_isRoot (a.map (T.ev x : T.R →+* ℂ)).ne_zero).subset ?_
  rintro _ ⟨y, e, rfl⟩
  rw [show P.map (T.ev x : T.R →+* ℂ) = P.map (T.ev y : T.R →+* ℂ) from Polynomial.ext fun n => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact Algebra.adjoin_le (S := AlgHom.equalizer (T.ev x) (T.ev y)) (by rintro _ ⟨i, rfl⟩; exact (congrFun e i).symm) ((m.full _).1 (c n).1)]
  exact Polynomial.IsRoot.map b
variable {F : ℕ → ℕ} (g : PolynomialRingsNs712 F)
include g
theorem polynomial_rings_le_lem_80 (j : ℕ) (x : ℕ) (h : j ≤ 9 := by omega) : A j x ≤ F x := (mono_eq_lem_126 h x).trans (g.le x)
theorem abs_exists_lem (j : ℕ) (h : j ≤ 99 := by omega) : F^[j] R ≤ IsCombinatoricsGraphLePred60 F R := Function.monotone_iterate_of_id_le (polynomial_rings_le_lem_80 g 0) h R
theorem matrixLinearDef_1292 (convexMeasureDef_320 : IsMatrixExistsPred116 F) (h : MatrixLinearNs14 m R) [Fintype ι] (u : ι → T.R) (c : Fintype.card ι ≤ R) (s : ∀ i, PolynomialRingsNs90 m R (u i))
    (Φ : ValuationSubring ℂ → (m.κ → ℂ) × (ι → ℂ) → Prop) (φ : ∀ V a V' a', ArtinGaloisNs1958 V a V' a' → Φ V a → Φ V' a')
    (a : IsPrimeValExistsPred4 fun _ V => ∀ x, Φ V (polynomial_rings_eq_lem_4492 m x, fun i => T.ev x (u i))) : Ab (F (F R)) fun _ V => ∀ x, Φ V (polynomial_rings_eq_lem_4492 m x, fun i => T.ev x (u i)) :=
  fun p b d V e x => polynomial_rings_le_lem_1060 (mvpoly_poly_eq_lem_4 (le_trans h.1 (polynomial_rings_le_lem_80 g 0 R)) ((matrix_linear_le_lem_1868 h.2.1 c).trans (polynomial_rings_le_lem_80 g 1 R)) (convexMeasureDef_320 T m R h ι u c s) φ
    (ArtinGaloisNs1208.artin_galois_eq_lem_722 a fun _ _ k => Set.forall_mem_range.2 k)) (polynomial_rings_le_lem_80 g 2 _) p b d V e _ ⟨x, rfl⟩
theorem core_arithmetic_lt_lem_330 (convexMeasureDef_320 : IsMatrixExistsPred116 F) : MvpolyPolyTotDegStruct32 (IsCombinatoricsGraphLePred60 F) := fun T m R h ι _ f u c a b P e o => by
  subst e
  exact polynomial_rings_le_lem_1060 (matrixLinearDef_1292 g convexMeasureDef_320 (polynomial_rings_le_lem_500 h (polynomial_rings_le_lem_80 g 0 R)) (fun o : Option ι => o.elim f u) (Fintype.card_option.trans_le
    ((c.trans_lt (lt_ack_right 6 R)).trans_le (polynomial_rings_le_lem_80 g 1 R))) (by rintro (_ | i); exacts [polynomial_rings_eq_lem_4984 a (polynomial_rings_le_lem_80 g 0 R), polynomial_rings_eq_lem_4984 (b i) (polynomial_rings_le_lem_80 g 0 R)])
    (fun V w => ∃ i, V.valuation (w.2 none) ≤ V.valuation (w.2 (some i)))
    (fun _ _ _ _ k => .imp fun i => (k (some (.inr (none, ()))) (some (.inr (some i, ())))).1) o) (abs_exists_lem g 3)
theorem prod_mem_of_submodule_lem_12 (matrix_linear_le_lem_1054 : PureShimura.MatrixLinearNs832.IsMvpolyPolyExistsPred266) (en : IsMatrixLinearExistsPred330 F) (convexMeasureDef_320 : IsMatrixExistsPred116 F) : M.IsMvpolyPolyExistsPred266 (IsCombinatoricsGraphLePred60 F) := fun T₁ m₁ R h T m L h' l p a b V c => by
  have e : ∀ V y j, (∃ t : ℂˣ, t.1 = L.s j y ∧ m.ArtinGaloisNs1088 V (t • L.l y)) ↔ CoreArithmeticNs3006 m.χ V fun i => T₁.ev y (L.lam j (m.z i)) := fun V y j => by
    refine ⟨fun ⟨t, u, v⟩ => by simp only [ArtinGaloisNs1208.mvpoly_poly_ideal_mem_lem_26 L u]; exact supp_val_iff_lem.1 v, fun v => ?_⟩
    obtain ⟨c, u, w⟩ := v.2
    obtain ⟨i, k⟩ := Finsupp.support_nonempty_iff.2 fun o : c = 0 => m.deg_lt_fld_2.1.ne' ((m.deg_lt_fld_2.2 c u).symm.trans (by rw [o, map_zero]))
    have n : L.s j y ≠ 0 := fun o => by simpa [(L.ev.2 j 1 _ (m.matrix_linear_mem_lem_1776 i)).2 y, o] using w i k
    simp only [ArtinGaloisNs1208.mvpoly_poly_ideal_mem_lem_26 L (t := .mk0 _ n) rfl] at v
    exact ⟨.mk0 _ n, rfl, supp_val_iff_lem.2 v⟩
  refine ⟨fun j f => polynomial_rings_mem_lem_564 _ fun i => polynomial_rings_le_lem_1060 ((en T₁ m₁ R h _).2 (l.2 j i)).2.1 (abs_exists_lem g 0) p a b V c, fun y k => ?_⟩
  exact (polynomial_rings_le_lem_1060 (matrixLinearDef_1292 g convexMeasureDef_320 (polynomial_rings_le_lem_500 h (polynomial_rings_le_lem_80 g 0 R)) (fun i : Fin L.N × m.κ => L.lam i.1 (m.z i.2)) ((Fintype.card_prod _ _).trans_le
    ((PolynomialRingsNs1080.core_arithmetic_eq_lem_826 ((Fintype.card_fin _).trans_le l.1) h'.2.1).trans ((mvpoly_poly_le_lem_174 (k := 1) h.1).trans (polynomial_rings_le_lem_80 g 1 R))))
    (fun i => polynomial_rings_eq_lem_4984 (l.2 i.1 i.2) (polynomial_rings_le_lem_80 g 0 R)) (fun V w => CoreArithmeticNs3006 m₁.χ V w.1 → ∃ j, CoreArithmeticNs3006 m.χ V fun i => w.2 (j, i))
    (fun _ _ _ _ k u v => (u ((k.poly_coeff_mem_of_mvpoly_lem _ fun i => .inl (i, ())).2 v)).imp fun j => (k.poly_coeff_mem_of_mvpoly_lem _ fun i => .inr ((j, i), ())).1)
    (ArtinGaloisNs1208.artin_galois_eq_lem_722 (matrix_linear_le_lem_1054 T T₁ m m₁ L).1 fun _ V k y u => (k.2 y (supp_val_iff_lem.2 u)).imp fun j => (e V y j).1)) (abs_exists_lem g 3) p a b V c y
      (supp_val_iff_lem.1 k)).imp fun j => (e V y j).2
end PureShimuraBounds.M.PolynomialRingsNs898
