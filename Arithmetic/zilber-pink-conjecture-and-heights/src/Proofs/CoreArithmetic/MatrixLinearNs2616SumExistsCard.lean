import Proofs.PolynomialRings.MatrixLinearNs2616MatrixDetEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2616
open PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.P PureShimura.MatrixLinearNs832
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext
open PolynomialRingsNs1434 (CoreArithmeticNs3880)
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p j N : ℕ} {f : T.R} {w w' : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ β : T.G}
  {s s' : ℂˣ} {Φ Φ' : LinearRecurrenceNs94 T} {x : T.X} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T} {𝓗 : Set T.G}

theorem sum_exists_of_card_lem_2 (G : ArtinGaloisNs636 m V p) {ι : Type} [Fintype ι] (y : ι → T.R) (a : ∀ i, y i ∈ T.polynomial_rings_exists_lem (m.Γ ⊓ val_lt_lem_128 g m.Γ) ∧ T.PolynomialRingsNs64 j (y i))
    (n : primeDef_258 m m g⁻¹ < Fintype.card ι) : ∃ (k : ℕ) (c : ι → m.A V ⊤), (∀ i, T.PolynomialRingsNs64 k (c i).1) ∧ (∃ i, c i ∉ m.coreArithmeticDef_62 V ⊤) ∧
      ∀ s Φ, PolynomialRingsNs1260 s g Φ → ∑ i, Φ (c i).1 * y i = 0 := by
  obtain ⟨k, c, d, u, e⟩ := rel G (polynomial_rings_exists_lem_58 g⁻¹) (fun i => T.ρ g (y i)) (fun i => ⟨fun γ l => by
    rw [← artin_galois_exists_lem_764, show γ * g = g * (g⁻¹ * γ * g⁻¹⁻¹) by group, artin_galois_exists_lem_764,
      (a i).1 (g⁻¹ * γ * g⁻¹⁻¹) ⟨l.2, show g * (g⁻¹ * γ * g⁻¹⁻¹) * g⁻¹ ∈ m.Γ by simpa [mul_assoc] using l.1⟩], artin_galois_eq_lem_2514 (a i).2⟩)
    (by rwa [Subgroup.inf_relIndex_left])
  refine ⟨k, c, d, u, fun s Φ b => finrank_inj_card_eq_lem fun x => ?_⟩
  have := congrArg (fun f => s.1 ^ k * T.ev (g • x) f) e
  simp only [map_sum, map_mul, T.matrix_linear_eq_lem_3452, map_zero, mul_zero, Finset.mul_sum, b _ _] at this ⊢
  exact (Finset.sum_congr rfl fun i _ => by rw [← mul_assoc]; exact congrArg (· * _) (d i s _)).trans this
theorem CoreArithmeticNs1380.le (G : ArtinGaloisNs636 m V p) (b : PolynomialRingsNs1260 s g Φ) (h : CoreArithmeticNs1380 m V p Φ w) : p ^ T.n ≤ primeDef_258 m m g⁻¹ := le_of_not_gt fun n => by
  obtain ⟨-, -, d, μ, a, h⟩ := h
  obtain ⟨k, c, e, ⟨i, u⟩, r⟩ := sum_exists_of_card_lem_2 G μ (fun i => ⟨submodule_matrix_exists_lem_4 inf_le_left (m.artin_galois_mem_lem_1256 (a i).1), (a i).2⟩) (by simpa using n)
  exact u (h k c e (by simp [r s Φ b]) i)
theorem mvpoly_poly_exists_of_finrank_lem_4 (G : ArtinGaloisNs636 m V p) (n : primeDef_258 m m g⁻¹ < 2 * p ^ T.n) {d d' e e' : ℕ} {μ μ' : (Fin T.n → Fin p) → T.R} {u u' : T.R}
    (a : ∀ i, μ i ∈ m.A V ⊤ ∧ T.PolynomialRingsNs64 d (μ i)) (a' : ∀ i, μ' i ∈ m.A V ⊤ ∧ T.PolynomialRingsNs64 d' (μ' i)) (b : u ∈ T.polynomial_rings_exists_lem (m.Γ ⊓ val_lt_lem_128 g m.Γ))
    (b' : u' ∈ T.polynomial_rings_exists_lem (m.Γ ⊓ val_lt_lem_128 g m.Γ)) (l : T.PolynomialRingsNs64 e u) (l' : T.PolynomialRingsNs64 e' u') (q : d' + e' = d + e) : ∃ (k : ℕ) (c c' : _ → m.A V ⊤),
      (∀ i, T.PolynomialRingsNs64 k (c i).1) ∧ (∀ i, T.PolynomialRingsNs64 k (c' i).1) ∧ ((∀ i, c i ∈ m.coreArithmeticDef_62 V ⊤) → ¬ ∀ i, c' i ∈ m.coreArithmeticDef_62 V ⊤) ∧ ∀ s Φ, PolynomialRingsNs1260 s g Φ →
        T.ι u * T.ι (∑ i, Φ (c i).1 * μ i) = -(T.ι u' * T.ι (∑ i, Φ (c' i).1 * μ' i)) := by
  obtain ⟨k, c, h, ⟨i, v⟩, r⟩ := sum_exists_of_card_lem_2 G (j := d + e) (Sum.elim (μ · * u) (μ' · * u')) (by
    rintro (i | i)
    exacts [⟨(SchemesCurvesNs450 _).mul_mem (submodule_matrix_exists_lem_4 inf_le_left (m.artin_galois_mem_lem_1256 (a i).1)) b, zmod_eq_lem_358 (a i).2 l⟩,
      ⟨(SchemesCurvesNs450 _).mul_mem (submodule_matrix_exists_lem_4 inf_le_left (m.artin_galois_mem_lem_1256 (a' i).1)) b', q ▸ zmod_eq_lem_358 (a' i).2 l'⟩]) (by simpa [two_mul] using n)
  refine ⟨k, c ∘ .inl, c ∘ .inr, fun _ => h _, fun _ => h _, fun y z => v (i.rec y z), fun s Φ b => eq_neg_of_add_eq_zero_left ?_⟩
  rw [← map_mul, ← map_mul, ← map_add, ← map_zero T.ι, ← r s Φ b, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  congr 2 <;> exact Finset.sum_congr rfl fun _ _ => by simp only [Function.comp, Sum.elim_inl, Sum.elim_inr]; ring
theorem sum_eq_lem_1798 (u : m.PolynomialRingsNs106 V w) (v : m.PolynomialRingsNs106 V (matrixLinearDef_962 Φ w)) {ι : Type} [Fintype ι] {μ : ι → T.R} (a : ∀ i, μ i ∈ m.A V ⊤) (c : ι → m.A V ⊤) :
    T.ι (∑ i, Φ (c i).1 * μ i) ∈ w ∧ ((∀ i, c i ∈ m.coreArithmeticDef_62 V ⊤) → w.valuation (T.ι (∑ i, Φ (c i).1 * μ i)) < 1) := by
  simp only [map_sum, map_mul T.ι]
  exact ⟨sum_mem fun i _ => mul_mem (val_iff_lem_326.1 (v _).1) (u ⟨_, a i⟩).1, fun h => w.valuation.map_sum_lt one_ne_zero fun i _ =>
    small (val_iff_lem_276.1 ((v _).2.2 (h i))) (u ⟨_, a i⟩).1⟩
theorem IsCoreArithmeticEqPred2 (G : ArtinGaloisNs636 m V p) (n : primeDef_258 m m g⁻¹ < 2 * p ^ T.n) (b : PolynomialRingsNs1260 s g Φ) (b' : PolynomialRingsNs1260 s' g Φ') (h : CoreArithmeticNs1380 m V p Φ w) (h' : CoreArithmeticNs1380 m V p Φ' w')
    (a : f ∈ T.polynomial_rings_exists_lem (m.Γ ⊓ val_lt_lem_128 g m.Γ)) (l : T.PolynomialRingsNs64 j f) (o : T.ι f ∈ w) (k : w'.valuation (T.ι f) < 1) : w.valuation (T.ι f) < 1 := by
  obtain ⟨u, v, d, μ, r, h⟩ := h
  obtain ⟨u', v', d', μ', r', h'⟩ := h'
  obtain ⟨i, z⟩ := val_exists_lem_120 G u
  have z' : w'.valuation (T.ι (m.z i)) = 1 := u'.tensor_liouville_prop_lem_2 (a := zmodZmodDef_140 m V i) fun y => ((u _).2.2 y).ne z
  have t := fun k => (SchemesCurvesNs450 _).pow_mem (submodule_matrix_exists_lem_4 (H := m.Γ) (A := m.Γ ⊓ val_lt_lem_128 g m.Γ) inf_le_left (m.core_arithmetic_mem_lem_118 i)) k
  obtain ⟨e, c, c', d1, d2, q, y⟩ := mvpoly_poly_exists_of_finrank_lem_4 G n r r' ((SchemesCurvesNs450 _).mul_mem a (t d')) (t (d + j)) (zmod_eq_lem_358 l (core_arithmetic_ne_zero_lem_506 i d')) (core_arithmetic_ne_zero_lem_506 i (d + j)) (by ring)
  have s1 := h' e c' d2 (by
    have := small (small k (pow_mem (coreArithmeticDef_610 u' i) d')) (sum_eq_lem_1798 u' v' (fun i => (r i).1) c).1
    rw [← map_pow, ← map_mul T.ι, y s' Φ' b'] at this
    simpa only [Valuation.map_neg, map_mul, map_pow, z', one_pow, one_mul] using this)
  refine mvpoly_poly_val_lt_lem_4 o fun o => q (h e c d1 ?_) s1
  have := artin_galois_le_of_matrix_prime_lem (pow_mem (coreArithmeticDef_610 u i) (d + j)) ((sum_eq_lem_1798 u v (fun i => (r' i).1) c').2 s1)
  rw [← map_pow, ← Valuation.map_neg, ← y s Φ b] at this
  simpa only [map_mul, map_pow, z, o, one_pow, one_mul] using this
theorem card_le_of_mvpoly_poly_lem_20 (h : CoreArithmeticNs3880 m.Γ 𝓗 N) (a : g ∈ 𝓗) : primeDef_258 m m g⁻¹ < N ∧ ∀ β ∈ 𝓗, N ≤ primeDef_258 m m g⁻¹ + primeDef_258 m m β⁻¹ → ∃ γ ∈ m.Γ, β * γ * g⁻¹ ∈ m.Γ := by
  obtain ⟨h, S, n, k⟩ := h
  choose! t t1 t2 using k
  have e : ∀ a ∈ 𝓗, ∀ b ∈ 𝓗, t a = t b → a⁻¹ * b ∈ m.Γ := fun a x b y z => by
    simpa [mul_assoc, z] using mul_mem (inv_mem (t2 a x)) (t2 b y)
  let φ : ∀ β ∈ 𝓗, CoreArithmeticNs816 m.Γ (val_lt_lem_128 β⁻¹ m.Γ) → S := fun β b q => ⟨t (q.out * β), t1 _ (h β b _ q.out.2).1⟩
  have i : ∀ β b, Function.Injective (φ β b) := fun β b q q' z => by
    rw [← q.out_eq, ← q'.out_eq]
    exact QuotientGroup.eq.2 (show β⁻¹ * (q.out⁻¹ * q'.out : m.Γ) * β⁻¹⁻¹ ∈ m.Γ by
      simpa [mul_assoc] using e _ (h β b _ q.out.2).1 _ (h β b _ q'.out.2).1 (congrArg Subtype.val z))
  refine ⟨(Nat.card_le_card_of_injective _ (i g a)).trans_lt (by simpa using n), fun β b l => by_contra fun z => l.not_gt ?_⟩
  have := Finite.of_injective _ (i g a)
  have := Finite.of_injective _ (i β b)
  refine Nat.card_sum.symm.trans_lt ((Nat.card_le_card_of_injective _ ((i g a).sumElim (i β b) fun q q' y => z ⟨_,
    e _ (h β b _ q'.out.2).1 _ (h g a _ q.out.2).1 (congrArg Subtype.val y.symm), ?_⟩)).trans_lt (by simpa using n))
  simpa [mul_assoc] using mul_mem (inv_mem q'.out.2) q.out.2
theorem CoreArithmeticNs1380.matrix_linear_eq_lem_120 (h : CoreArithmeticNs1380 m V p Φ w) (a : γ ∈ m.Γ) (e : ∀ f ∈ m.A V ⊤, T.ρ γ (Φ' f) = Φ f) : CoreArithmeticNs1380 m V p Φ' (matrixLinearDef_962 (T.ρ γ) w) := by
  obtain ⟨u, v, d, μ, r, h⟩ := h
  refine ⟨polynomial_rings_mem_lem_330 u a, fun b => ?_, d, μ, r, fun k c l y => h k c l ?_⟩
  · simpa only [val_iff_lem_326, val_iff_lem_276, e _ b.2] using v b
  · simpa only [map_sum (T.ρ γ), map_mul (T.ρ γ), e _ (c _).2, m.artin_galois_mem_lem_1256 (r _).1 γ a] using val_iff_lem_276.1 y
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (G : ArtinGaloisNs636 m V p) (B : CoreArithmeticNs3880 m.Γ 𝓗 (2 * p ^ T.n)) (a : g ∈ 𝓗) (a' : β ∈ 𝓗) (b : PolynomialRingsNs1260 s g Φ) (b' : PolynomialRingsNs1260 s' β Φ') (h : CoreArithmeticNs1380 m V p Φ w)
    (h' : CoreArithmeticNs1380 m V p Φ' w') : ∃ γ ∈ m.Γ, β * γ * g⁻¹ ∈ m.Γ ∧ ∀ j, ∀ f ∈ T.polynomial_rings_exists_lem (m.Γ ⊓ val_lt_lem_128 g m.Γ), T.PolynomialRingsNs64 j f → T.ι f ∈ w →
      w'.valuation (T.ι (T.ρ γ f)) < 1 → w.valuation (T.ι f) < 1 := by
  obtain ⟨γ, k, l⟩ := (card_le_of_mvpoly_poly_lem_20 B a).2 β a' (two_mul (p ^ T.n) ▸ add_le_add (h.le G b) (h'.le G b'))
  refine ⟨γ, k, l, fun j f c d o y => IsCoreArithmeticEqPred2 G (card_le_of_mvpoly_poly_lem_20 B a).1 b (matrix_linear_eq_lem_2158 b' g) h (h'.matrix_linear_eq_lem_120 k fun f r => ?_) c d o (val_iff_lem_276.2 y)⟩
  rw [AlgEquiv.trans_apply, ← artin_galois_exists_lem_764, ← matrix_linear_eq_lem_6188 b', show β * (γ * (g⁻¹ * β)) * β⁻¹ = β * γ * g⁻¹ by group, m.artin_galois_mem_lem_1256 r _ l]
theorem val_lt_lem_72 (G : ArtinGaloisNs636 m V p) (u : m.PolynomialRingsNs106 V w) (h : w.valuation (T.ι f) < 1) : ∃ c : AlgebraicNumbers, V.valuation (c : ℂ) < 1 ∧
    T.ι (algebraMap AlgebraicNumbers T.R c⁻¹ * f) ∈ w ∧ f = algebraMap AlgebraicNumbers T.R c * (algebraMap AlgebraicNumbers T.R c⁻¹ * f) := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨c, e⟩ := G.val u (T.ι f)
  refine ⟨c, (u.val_iff_lem_138 c).1 (e ▸ h), ?_, ?_⟩
  · rw [map_mul, show T.ι _ = _ from map_inv₀ (T.ι.comp (algebraMap AlgebraicNumbers T.R)) c, inv_mul_eq_div]; exact val_iff_lem_160 e.le
  · by_cases z : c = 0
    · simpa [z] using e
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ z, map_one, one_mul]
theorem SchemesCurvesNs286.matrix_linear_exists_lem_22 (G : ArtinGaloisNs636 m V p) (n : primeDef_258 m m g⁻¹ < 2 * p ^ T.n) (b : PolynomialRingsNs1260 s g Φ) (F : SchemesCurvesNs286 m V p Φ w) (h : CoreArithmeticNs1380 m V p Φ w) :
    CoreArithmeticNs518 m V w (m.Γ ⊓ val_lt_lem_128 g m.Γ) := by
  intro γ a k
  obtain ⟨u, v, d, μ, r, h⟩ := h
  obtain ⟨i, z⟩ := val_exists_lem_120 G u
  have z' := F.val_eq_lem_462 z
  let E := T.ext (T.ρ γ).toRingEquiv
  have eι : ∀ f, E (T.ι f) = T.ι (T.ρ γ f) := matrix_linear_eq_lem_8470 _
  have linear_recurrence_eq_lem_486 : ∀ j, ∀ f ∈ T.polynomial_rings_exists_lem (m.Γ ⊓ val_lt_lem_128 g m.Γ), T.PolynomialRingsNs64 j f → T.ι f ∈ w →
      E (T.ι f) ∈ w ∧ (w.valuation (T.ι f) = 1 → w.valuation (E (T.ι f)) = 1) := fun j f c l o => by
    obtain ⟨t, e, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := artin_galois_mem_of_mvpoly_poly_lem_12 G inf_le_left u c o l
    have matrix_linear_eq_lem_8308 := subsetEqualIndicator (val_lt_lem_206 u (IsAbsLtPred30 a e1)) fun y => (k t e e1 e2 y).ne matrix_linear_eq_lem_9940
    have core_arithmetic_eq_lem_18972 := val_lt_lem_206 u (IsAbsLtPred30 a matrix_linear_eq_lem_662)
    have h_eq_hyp_5750 := k _ _ matrix_linear_eq_lem_662 (zmod_eq_lem_358 e2 l)
    simp only [map_mul (T.ρ γ), map_mul T.ι, val_mem_lem_64 matrix_linear_eq_lem_8308, val_mem_lem_64 matrix_linear_eq_lem_9940] at core_arithmetic_eq_lem_18972 h_eq_hyp_5750
    exact (eι f).symm ▸ ⟨val_sum_ne_zero_lem matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972, fun y => subsetEqualIndicator (val_sum_ne_zero_lem matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972) fun q => (h_eq_hyp_5750 q).ne y⟩
  have linear_recurrence_eq_lem_500 := fun l => linear_recurrence_eq_lem_486 1 _ (core_arithmetic_eq_lem_25726 b (m.core_arithmetic_mem_lem_118 l)) ((core_arithmetic_eq_lem_19954 b).2 (m.matrix_linear_mem_lem_1776 l)) (F.mem l)
  let ξ := fun l => T.ι (Φ (m.z l)) * (T.ι (Φ (m.z i)))⁻¹
  haveI : Nonempty m.κ := ⟨i⟩
  obtain ⟨l, IsMatrixLinearLePred76⟩ := Finite.exists_max fun l => w.valuation (E (ξ l) - ξ l)
  set M := w.valuation (E (ξ l) - ξ l) with hM
  have artin_galois_le_lem_818 : ∀ x y, x ∈ w → w.valuation y ≤ M → w.valuation (x * y) ≤ M := fun x y q t =>
    (map_mul _ x y).trans_le ((mul_le_mul' (witt_subspace_le_of_fin_place_ideal_lem_2 q) t).trans_eq (one_mul M))
  let S : Subring T.Ω :=
    { carrier := {y | y ∈ w ∧ E y ∈ w ∧ w.valuation (E y - y) ≤ M}
      mul_mem' := fun {x y} q t => ⟨mul_mem q.1 t.1, map_mul E x y ▸ mul_mem q.2.1 t.2.1, by
        rw [map_mul E, show E x * E y - x * y = E x * (E y - y) + y * (E x - x) by ring]
        exact w.valuation.map_add_le (artin_galois_le_lem_818 _ _ q.2.1 t.2.2) (artin_galois_le_lem_818 _ _ t.1 q.2.2)⟩
      one_mem' := ⟨one_mem _, by simp, by simp⟩
      add_mem' := fun {x y} q t => ⟨add_mem q.1 t.1, map_add E x y ▸ add_mem q.2.1 t.2.1, by
        rw [map_add E, add_sub_add_comm]; exact w.valuation.map_add_le q.2.2 t.2.2⟩
      zero_mem' := ⟨zero_mem _, by simp, by simp⟩
      neg_mem' := fun {x} q => ⟨neg_mem q.1, map_neg E x ▸ neg_mem q.2.1, by
        rw [map_neg E, ← neg_sub', Valuation.map_neg]; exact q.2.2⟩ }
  have can : ∀ D ∈ S, w.valuation D = 1 → ∀ y, E y ∈ w → y * D ∈ S → y ∈ S := fun D q t y o e => ⟨val_sum_ne_zero_lem t (mul_comm y D ▸ e.1), o, by
    rw [← val_mem_lem_64 t, show D * (E y - y) = (E (y * D) - y * D) - E y * (E D - D) by rw [map_mul]; ring]
    exact w.valuation.map_sub_le e.2.2 (artin_galois_le_lem_818 _ _ o q.2.2)⟩
  have matrix_linear_exists_lem_1118 : ∀ f ∈ m.A V ⊤, T.ι f ∈ S := fun f q => by
    have : E (T.ι f) = T.ι f := (eι f).trans (congrArg _ (m.artin_galois_mem_lem_1256 q γ a))
    exact ⟨(u ⟨f, q⟩).1, this.symm ▸ (u ⟨f, q⟩).1, by simp [this]⟩
  have core_arithmetic_le_lem_4728 := (mvpoly_poly_tot_deg_iff_lem_10.1 z').2.2
  have core_arithmetic_le_lem_2850 : E (T.ι (Φ (m.z i)))⁻¹ ∈ w := map_inv₀ E _ ▸ (mvpoly_poly_tot_deg_iff_lem_10.1 ((linear_recurrence_eq_lem_500 i).2 z')).2.2
  have h_mem_hyp_2408 : ∀ f ∈ m.A V ⊤, absDef_436 (T.ι.comp (Φ : T.R →+* T.R)) (T.ι (Φ (m.z i)))⁻¹ f ∈ S := m.core_arithmetic_le_lem_2526 (S := S.comap _)
    (fun c q => by rw [Subring.mem_comap, matrix_linear_iff_lem_500 _ _ (matrix_linear_mem_lem_526 c)]; simpa using matrix_linear_exists_lem_1118 _ (m.matrix_linear_mem_lem_932 q)) fun l => by
      rw [Subring.mem_comap, matrix_linear_iff_lem_500 _ _ (m.matrix_linear_mem_lem_1776 l), pow_one]
      exact ⟨mul_mem (F.mem l) core_arithmetic_le_lem_4728, map_mul E _ _ ▸ mul_mem (linear_recurrence_eq_lem_500 l).1 core_arithmetic_le_lem_2850, IsMatrixLinearLePred76 l⟩
  have key : ∀ j, ∀ f ∈ T.polynomial_rings_exists_lem (m.Γ ⊓ val_lt_lem_128 g m.Γ), T.PolynomialRingsNs64 j f → T.ι f ∈ w → T.ι f ∈ S := fun j f c t o => by
    obtain ⟨e, c, c', d1, d2, q, y⟩ := mvpoly_poly_exists_of_finrank_lem_4 G n r r c ((SchemesCurvesNs450 _).pow_mem (submodule_matrix_exists_lem_4 inf_le_left (m.core_arithmetic_mem_lem_118 i)) j) t (core_arithmetic_ne_zero_lem_506 i j) rfl
    replace y := y s Φ b
    have matrix_linear_le_lem_2338 : ∀ c : _ → m.A V ⊤, (∀ a, T.PolynomialRingsNs64 e (c a).1) → T.ι (∑ a, Φ (c a).1 * μ a) * (T.ι (Φ (m.z i)))⁻¹ ^ e ∈ S := fun c d => by
      rw [map_sum, Finset.sum_mul]
      refine sum_mem fun a _ => ?_
      convert mul_mem (h_mem_hyp_2408 _ (c a).2) (matrix_linear_exists_lem_1118 _ (r a).1) using 1
      rw [matrix_linear_iff_lem_500 _ _ (d a), map_mul]; exact mul_right_comm _ _ _
    refine can _ (matrix_linear_le_lem_2338 c d1) ?_ _ (linear_recurrence_eq_lem_486 j f ‹_› t o).1 ?_
    · rw [map_mul, subsetEqualIndicator (sum_eq_lem_1798 u v (fun i => (r i).1) c).1 fun x => q (h e c d1 x) (h e c' d2 ?_)]
      · simp [z']
      · simpa only [y, Valuation.map_neg, map_mul w.valuation, map_pow, z, one_pow, one_mul] using artin_galois_le_of_matrix_prime_lem o x
    · rw [← mul_assoc, y, neg_mul, mul_assoc]; exact neg_mem (mul_mem (matrix_linear_exists_lem_1118 _ (pow_mem (m.core_arithmetic_mem_lem_880 V i) j)) (matrix_linear_le_lem_2338 c' d2))
  obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938⟩ := val_lt_lem_72 G u (F.fr l i)
  have y := (mul_mem (key _ _ ((SchemesCurvesNs450 _).mul_mem ((SchemesCurvesNs450 _).algebraMap_mem _) (polynomial_rings_mem_lem_574 b l i).2) (matrix_linear_eq_lem_486 _ (polynomial_rings_mem_lem_574 b l i).1) c2)
    (can _ (key 1 _ (core_arithmetic_eq_lem_25726 b (m.core_arithmetic_mem_lem_118 i)) ((core_arithmetic_eq_lem_19954 b).2 (m.matrix_linear_mem_lem_1776 i)) (F.mem i)) z' _ core_arithmetic_le_lem_2850 (by
      rw [inv_mul_cancel₀ (mvpoly_poly_tot_deg_iff_lem_10.1 z').1]; exact one_mem _))).2.2
  set Y := T.ι (algebraMap AlgebraicNumbers T.R c⁻¹ * polynomial_rings_eq_lem_78 p Φ l i) * (T.ι (Φ (m.z i)))⁻¹ with hY
  have e : T.ι (m.z i ^ p) * ξ l = T.ι (algebraMap AlgebraicNumbers T.R c) * Y + T.ι (m.z l ^ p) := by
    have := (mvpoly_poly_tot_deg_iff_lem_10.1 z').1
    rw [hY, ← mul_assoc (T.ι _) (T.ι _), ← mul_assoc (T.ι _) (T.ι _), ← map_mul T.ι (algebraMap _ _ c), ← matrix_linear_eq_lem_12938]
    simp only [map_sub, map_mul]; field_simp; ring
  have e' := congrArg E e
  simp only [map_mul E, map_add E, eι, AlgEquiv.commutes, m.artin_galois_mem_lem_1256 (pow_mem (m.core_arithmetic_mem_lem_880 (K := ⊤) V _) p) γ a] at e'
  have M0 : M = 0 := by_contra fun q => lt_irrefl M (by
    conv_lhs => rw [hM, ← val_mem_lem_64 (x := T.ι (m.z i ^ p)) (by simp [z]), mul_sub, e', e, add_sub_add_right_eq_sub, ← mul_sub, map_mul]
    exact (mul_le_mul' le_rfl y).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 q) ((u.val_iff_lem_138 c).2 c1)))
  obtain ⟨hp, _, _, _, -, G⟩ := G
  obtain ⟨x, -⟩ := G.polynomial_rings_prop_of_mvpoly_poly_lem_412
  refine m.core_arithmetic_eq_lem_24706 (x := x) (polynomial_rings_exists_lem_58 g) inf_le_left a fun f q => .trans (congrArg _ (.symm ?_)) (T.matrix_linear_eq_lem_3452 γ f x)
  obtain ⟨e, t⟩ := G.ideal_prime_le_lem_8 hp q
  refine mul_left_cancel₀ (pow_ne_zero e (Nat.cast_ne_zero.2 hp.ne_zero)) (.trans (by simp) (?_ : T.ρ γ (p ^ e * f) = _))
  rw [poly_coeff_nat_deg_mem_lem_2 ((p : T.R) ^ e * f), map_sum]
  refine Finset.sum_congr rfl fun k _ => inj_eq_lem_352 ((eι _).symm.trans (sub_eq_zero.1 (w.valuation.zero_iff.1 (le_zero_iff.1 ?_))))
  exact M0 ▸ (key k _ (m.val_exists_lem_148.1 (MatrixLinearNs1644.coeff_mem_lem_16 t k)).1 (coeff_eq_lem_306 _ k) (val_lt_lem_206 u (MatrixLinearNs1644.coeff_mem_lem_16 t k))).2.2

end PureShimura.MatrixLinearNs2616
