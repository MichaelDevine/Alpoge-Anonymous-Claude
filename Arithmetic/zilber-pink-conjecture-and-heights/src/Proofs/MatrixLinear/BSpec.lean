import Proofs.ComplexAnalytic.MatrixLinearNs14ComplexAnalyticNs58
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs2132
import Proofs.MatrixLinear.PolynomialRingsNs2190SumExistsLin

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs14.B
open PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 MvPolynomial PureShimura.PolynomialRingsNs2190 PureShimura.TensorLiouvilleNs16.T
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {A : Subgroup T.G} {x x' : T.X} {ι : Type} {H F : T.X → ℂ} {j : ℕ}

theorem spec [Fintype ι] (c : ι → ℂ) (g : ι → T.R) (h : ∀ x, ∑ i, c i * T.ev x (g i) = 0) (Λ : ℂ →ₗ[AlgebraicNumbers] AlgebraicNumbers) :
    ∑ i, Λ (c i) • g i = 0 := by
  let b := Module.Basis.ofVectorSpace AlgebraicNumbers T.R
  have li : LinearIndependent ℂ fun k x => T.ev x (b k) := LinearIndependent.comp (T.ind _ b.linearIndependent.linearIndepOn_id)
    (fun k => ⟨b k, k, rfl⟩) fun _ _ e => b.injective (congrArg Subtype.val e)
  let φ := (Finsupp.mapRange.linearMap (Algebra.linearMap AlgebraicNumbers ℂ)).comp b.repr.toLinearMap
  have e : ((Finsupp.linearCombination ℂ fun k x => T.ev x (b k)).restrictScalars AlgebraicNumbers).comp φ =
      LinearMap.pi fun x => (T.ev x).toLinearMap := b.ext fun k => by ext x; simp [φ]
  have z : ∑ i, c i • φ (g i) = 0 := linearIndependent_iff.1 li _ (by
    rw [map_sum]; ext x
    refine Eq.trans ?_ (h x)
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact congrArg (c i * · x) (LinearMap.congr_fun e (g i)))
  refine b.repr.injective (Finsupp.ext fun k => ?_)
  have := congrArg (fun F => Λ (F k)) z
  simp only [Finsupp.finset_sum_apply, map_sum, map_smul, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply, map_zero] at this ⊢
  refine (Finset.sum_congr rfl fun i _ => ?_).trans this
  rw [mul_comm, mul_comm (c i)]
  exact (Λ.map_smul _ _).symm
theorem sum_mem_lem_240 [Fintype ι] {c : ι → ℂ} {g : ι → T.R} (e : ∀ x, H x = ∑ i, c i * T.ev x (g i)) (h : ∀ a ∈ A, ∀ x, H (a • x) = H x)
    (Λ : ℂ →ₗ[AlgebraicNumbers] AlgebraicNumbers) : ∑ i, Λ (c i) • g i ∈ T.polynomial_rings_exists_lem A := fun a k => by
  have := spec c (fun i => T.ρ a (g i) - g i) (fun x => by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, artin_galois_eq_lem_146, ← e, h _ (inv_mem k), sub_self]) Λ
  simpa only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero, map_sum, map_smul] using this
theorem supp_iff_lem_4 {S : Set T.R} (h : H ∈ Submodule.span ℂ ((fun f x => T.ev x f) '' S)) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ S) ∧ ∀ x, H x = ∑ i, c i * T.ev x (f i) := by
  obtain ⟨l, c, g, rfl⟩ := Submodule.mem_span_set'.1 h
  choose f a b using fun i => (g i).2
  exact ⟨l, c, f, a, fun x => by simp only [Finset.sum_apply, ← b, Pi.smul_apply, smul_eq_mul]⟩
def TensorLiouvilleNs180 (T : CombinatoricsGraphNs618) : Subalgebra ℂ (T.X → ℂ) := Algebra.adjoin ℂ (Set.range fun f x => T.ev x f)
theorem sum_exists_lem_60 (h : H ∈ TensorLiouvilleNs180 T) (i : ∀ a ∈ A, ∀ x, H (a • x) = H x) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ T.polynomial_rings_exists_lem A) ∧ ∀ x, H x = ∑ i, c i * T.ev x (f i) := by
  obtain ⟨l, c, g, -, e⟩ := supp_iff_lem_4 (S := Set.univ) (Submodule.span_mono (fun _ q => Set.image_univ.ge ((Submonoid.closure_le (S :=
    MonoidHom.mrange (Pi.ringHom fun x => (T.ev x : T.R →+* ℂ)))).2 (fun _ => id) q)) ((Algebra.adjoin_eq_span ℂ _).le h))
  refine supp_iff_lem_4 (Submodule.span_mono ?_ (Set.mem_of_eq_of_mem (by ext x; simp [e]) (sum_eq_of_has_deriv_lem (k := AlgebraicNumbers) Finset.univ c fun i x => T.ev x (g i))))
  rintro _ ⟨Λ, rfl⟩
  exact ⟨_, sum_mem_lem_240 e i Λ, by ext x; simp [Algebra.smul_def]⟩
theorem artin_galois_eq_of_mvpoly_poly_lem_90 {R : Type} [CommRing R] [Algebra R ℂ] (y : ι → T.X → ℂ) (P : MvPolynomial ι R) (x : T.X) :
    aeval y P x = aeval (y · x) P := comp_aeval_apply _ (Pi.evalAlgHom R (fun _ => ℂ) x) P
def MatrixLinearNs2718 (y : ι → T.R) (u : T.R) (F : T.X → ℂ) : Prop := ∀ x₀, T.ev x₀ u ≠ 0 → ∃ P Q : MvPolynomial ι ℂ,
  aeval (fun i => T.ev x₀ (y i)) Q ≠ 0 ∧ ∀ x, T.ev x u ≠ 0 → F x * aeval (fun i => T.ev x (y i)) Q = aeval (fun i => T.ev x (y i)) P
theorem core_arithmetic_exists_of_log_surj_lem [Finite ι] {y : ι → T.R} {u : T.R} (h : MatrixLinearNs2718 y u F) {c} (k : c ∈ m.χ) :
    ∃ n, (fun x => T.ev x ((m.prod_eq_lem_2 c * u) ^ (n + 1)) * F x) ∈ TensorLiouvilleNs180 T := by
  let Y : Option (ι ⊕ m.κ) → T.R := fun o => o.elim u (Sum.elim y m.z)
  let ε : MvPolynomial _ ℂ →ₐ[ℂ] (T.X → ℂ) := aeval fun i x => T.ev x (Y i)
  have r : ∀ P, ε P ∈ TensorLiouvilleNs180 T := fun P => (Algebra.adjoin_mono (Set.range_comp_subset_range Y _))
    ((Algebra.adjoin_range_eq_range_aeval ℂ _).ge ⟨P, rfl⟩)
  let 𝔞 : Ideal (MvPolynomial (Option (ι ⊕ m.κ)) ℂ) := ⟨⟨⟨{Q | ε Q * F ∈ TensorLiouvilleNs180 T}, fun a b => by
    simpa only [Set.mem_setOf_eq, map_add, add_mul] using add_mem a b⟩, by simp⟩, fun P Q a => by
      simpa only [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_assoc] using mul_mem (r P) a⟩
  obtain ⟨n, e⟩ : (c.prod fun i j => X (some (.inr i)) ^ j) * X none ∈ 𝔞.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine fun ξ z => by_contra fun n => ?_
    simp only [map_mul, Finsupp.prod, map_prod, map_pow, aeval_X, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, not_exists, not_and] at n
    obtain ⟨A, l, fx⟩ := m.polynomial_rings_lt_lem_186 Y
    obtain ⟨x, e⟩ := m.artin_galois_eq_of_prime_lem_122 (aeval Y) (aeval ξ) l.op (fun s => (Algebra.adjoin_le (S := SchemesCurvesNs450 A) (Set.range_subset_iff.2 fx))
      ((Algebra.adjoin_range_eq_range_aeval AlgebraicNumbers _).ge ⟨s, rfl⟩)) (fun s q => (aeval_map_algebraMap ℂ ξ s).symm.trans (z _ (show _ ∈ TensorLiouvilleNs180 T by
        rw [show ε (map (algebraMap AlgebraicNumbers ℂ) s) = 0 from _root_.funext fun x => by
          rw [artin_galois_eq_of_mvpoly_poly_lem_90, aeval_map_algebraMap, ← comp_aeval_apply, q, map_zero]; rfl, zero_mul]; exact zero_mem _)))
      (fun i => X (some (.inr i))) (fun i => aeval_X _ _) ⟨c, k, fun i a q => n.1 i a (by
        rw [aeval_X] at q; rw [q, zero_pow (Finsupp.mem_support_iff.1 a)])⟩
    obtain rfl : ξ = fun i => T.ev x (Y i) := _root_.funext fun i => by simpa using e (X i)
    obtain ⟨P, Q, a, b⟩ := h x n.2
    refine mul_ne_zero n.2 a (Eq.trans ?_ (z (X none * rename (some ∘ .inl) Q) (show _ ∈ TensorLiouvilleNs180 T from
      Set.mem_of_eq_of_mem (Eq.symm ?_) (r (X none * rename (some ∘ .inl) P)))))
    · rw [map_mul, aeval_X, aeval_rename]; rfl
    · ext x
      simp only [ε, Pi.mul_apply, artin_galois_eq_of_mvpoly_poly_lem_90, map_mul, aeval_X, aeval_rename]
      by_cases q : T.ev x u = 0
      · simp [Y, q]
      · exact (congrArg _ ((b x q).symm.trans (mul_comm _ _))).trans (mul_assoc _ _ _).symm
  refine ⟨n, Set.mem_of_eq_of_mem ?_ (show _ ∈ TensorLiouvilleNs180 T from 𝔞.pow_mem_of_pow_mem e n.le_succ)⟩
  ext x
  simp [ε, Y, MatrixLinearNs1644.prod_eq_lem_2, Finsupp.prod]
theorem tensor_liouville_le_lem_2 [Fintype ι] (a ξ : ι → V) (u : V.valuation (∑ i, (a i).1 * ξ i) = 1) : ∃ l : ι → AlgebraicNumbers, (∀ i, (l i : ℂ) ∈ V) ∧
    V.valuation (∑ i, (l i).1 * ξ i) = 1 ∧ ∀ η : ι → V, (∀ i, (η i).1 ∈ AlgebraicNumbers) → V.valuation (∑ i, (l i).1 * η i) = 1 →
      V.valuation (∑ i, (a i).1 * η i) = 1 := by
  let r := IsLocalRing.residue V
  have linear_recurrence_eq_lem_486 : ∀ a : V, V.valuation a = 1 ↔ r a ≠ 0 := fun a => ((IsLocalRing.residue_ne_zero_iff_isUnit a).trans (V.valuation_eq_one_iff a)).symm
  have linear_recurrence_eq_lem_500 : ∀ a ξ : ι → V, V.valuation (∑ i, (a i).1 * ξ i) = 1 ↔ ∑ i, r (a i) • r (ξ i) ≠ 0 := fun a ξ => by
    simpa using linear_recurrence_eq_lem_486 (∑ i, a i * ξ i)
  let k : Subfield (IsLocalRing.ResidueField V) := ⟨(AlgebraicNumbers.toSubalgebra.toSubring.comap V.subtype).map r, by
    rintro _ ⟨c, q, rfl⟩
    by_cases z : r c = 0
    · exact ⟨c, q, by rw [z, inv_zero]⟩
    have v := (linear_recurrence_eq_lem_486 c).2 z
    exact ⟨⟨c.1⁻¹, inv_mem' V v.not_lt⟩, AlgebraicNumbers.inv_mem q, eq_inv_of_mul_eq_one_left ((map_mul r _ _).symm.trans
      ((congrArg r (Subtype.ext (inv_mul_cancel₀ fun e => by simp [e] at v))).trans (map_one r)))⟩⟩
  obtain ⟨Λ, n⟩ := sum_ne_zero_lem_90 (k := k) ((linear_recurrence_eq_lem_500 _ _).1 u)
  choose l q e using fun i => (Λ (r (a i))).2
  refine ⟨fun i => ⟨l i, q i⟩, fun i => (l i).2, (linear_recurrence_eq_lem_500 l ξ).2 (by simp only [e]; exact n), fun η s t => (linear_recurrence_eq_lem_500 _ _).2 fun z => (linear_recurrence_eq_lem_500 l η).1 t ?_⟩
  have := congrArg (fun y => (Λ y).1) z
  simp only [map_sum, map_zero, AddSubmonoidClass.coe_finset_sum] at this
  refine (Finset.sum_congr rfl fun i _ => ?_).trans this
  rw [smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (r (a i)), e]
  exact (congrArg Subtype.val (Λ.map_smul ⟨r (η i), η i, s i, rfl⟩ _)).symm
theorem coeff_sum_eq_lem_46 [Fintype ι] {a : ι → ℂ} {b : ι → T.R} (h : MatrixLinearNs2814 j H) (e : ∀ x, H x = ∑ i, a i * T.ev x (b i)) (x : T.X) :
    H x = ∑ i, a i * T.ev x ((T.artinGaloisDef_1432 (b i)).coeff j) := by
  have := Polynomial.eq_of_infinite_eval_eq (.monomial j (H x)) (∑ i, .C (a i) * (T.artinGaloisDef_1432 (b i)).map (T.ev x : T.R →+* ℂ))
    ((Set.finite_singleton 0).infinite_compl.mono fun s (z : s ≠ 0) => by
      have := (h (.mk0 s z) x).symm.trans (e _)
      simp only [← artin_galois_eq_lem_920, Units.val_mk0] at this
      simpa [Polynomial.eval_finset_sum, Polynomial.eval_map, mul_comm] using this)
  simpa using congrArg (·.coeff j) this
def LinearRecurrenceNs138 (V : ValuationSubring ℂ) : Subring (ℂ × ℂ) where
  carrier := {p | p.1 ∈ V ∧ p.2 ∈ V ∧ V.valuation (p.1 - p.2) < 1}
  one_mem' := ⟨one_mem V, one_mem V, by simp⟩
  zero_mem' := ⟨zero_mem V, zero_mem V, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, by
    rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm]; exact V.valuation.map_add_lt a.2.2 b.2.2⟩
  neg_mem' a := ⟨neg_mem a.1, neg_mem a.2.1, by rw [Prod.fst_neg, Prod.snd_neg, neg_sub_neg, Valuation.map_sub_swap]; exact a.2.2⟩
  mul_mem' := fun {p q} a b => ⟨mul_mem a.1 b.1, mul_mem a.2.1 b.2.1, by
    rw [Prod.fst_mul, Prod.snd_mul, show p.1 * q.1 - p.2 * q.2 = p.1 * (q.1 - q.2) + q.2 * (p.1 - p.2) by ring]
    exact V.valuation.map_add_lt ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 a.1)).trans_lt b.2.2))
      ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 b.2.1)).trans_lt a.2.2))⟩
section
variable {a a' b b' : ℂ}
theorem core_arithmetic_ne_zero_lem_16 (u : V.valuation a = 1) : a ≠ 0 := fun z => by simp [z] at u
theorem core_arithmetic_mem_lem_318 (u : V.valuation a = 1) : a ∈ V := (V.valuation_le_one_iff _).1 u.le
theorem val_mem_lem_88 (h : a ∈ V) (k : b ∈ V) (u : V.valuation (a * b) = 1) : V.valuation a = 1 ∧ V.valuation b = 1 :=
  (IsUnit.mul_iff.1 ((V.valuation_eq_one_iff (⟨a, h⟩ * ⟨b, k⟩)).2 u)).imp (V.valuation_eq_one_iff _).1 (V.valuation_eq_one_iff _).1
theorem val_mem_lem_80 (h : a ∈ V) : (a, a) ∈ LinearRecurrenceNs138 V := ⟨h, h, by simp⟩
theorem val_mem_lem_12 (h : (a, a') ∈ LinearRecurrenceNs138 V) (u : V.valuation a = 1) : V.valuation a' = 1 :=
  (V.valuation.map_eq_of_sub_lt ((V.valuation.map_sub_swap _ _).trans_lt (h.2.2.trans_eq u.symm))).trans u
theorem val_mem_lem_24 (h : (a, a') ∈ LinearRecurrenceNs138 V) (u : V.valuation a = 1) : (a⁻¹, a'⁻¹) ∈ LinearRecurrenceNs138 V := ⟨inv_mem' V u.not_lt, inv_mem' V (val_mem_lem_12 h u).not_lt, by
  rw [inv_sub_inv (core_arithmetic_ne_zero_lem_16 u) (core_arithmetic_ne_zero_lem_16 (val_mem_lem_12 h u)), map_div₀, map_mul, u, val_mem_lem_12 h u, one_mul, div_one, Valuation.map_sub_swap]; exact h.2.2⟩
theorem matrix_linear_mem_of_val_lem_14 (h : (a, a') ∈ LinearRecurrenceNs138 V) (u : V.valuation a = 1) (k : (a * b, a' * b') ∈ LinearRecurrenceNs138 V) : (b, b') ∈ LinearRecurrenceNs138 V := by
  simpa [core_arithmetic_ne_zero_lem_16 u, core_arithmetic_ne_zero_lem_16 (val_mem_lem_12 h u)] using mul_mem (val_mem_lem_24 h u) k
end
theorem matrix_linear_eq_lem_2862 {f} (h : T.PolynomialRingsNs64 j f) (s : ℂˣ) (x : T.X) : T.ev (s • x) f = s.1 ^ j * T.ev x f := h s x
theorem combinatorics_graph_prop_lem_2 (R : Type) [CommRing R] (I : Fin j → ι) : (∏ l, X (I l) : MvPolynomial ι R).IsHomogeneous j := by
  simpa using IsHomogeneous.prod Finset.univ (fun l => X (I l)) (fun _ => 1) fun _ _ => isHomogeneous_X R _
def combinatorics_graph_eq_lem_5482 (x x' : T.X) : T.R →+* ℂ × ℂ := (T.ev x : T.R →+* ℂ).prod (T.ev x')
theorem matrix_linear_mem_lem_2312 (h : m.MatrixLinearNs774 V A x x') {f} (k : f ∈ m.B V A) : (T.ev x f, T.ev x' f) ∈ LinearRecurrenceNs138 V := ⟨val_lt_lem_84 h.1.1 k, val_lt_lem_84 h.2.1.1 k, h.2.2 f k⟩
theorem poly_val_mem_lem (a : m.ArtinGaloisNs1088 V x) (b : m.ArtinGaloisNs1088 V x') (h : ∀ j, ∀ f ∈ m.B V A, T.PolynomialRingsNs64 j f → (T.ev x f, T.ev x' f) ∈ LinearRecurrenceNs138 V) : m.MatrixLinearNs774 V A x x' :=
  ⟨a, b, fun f k => (show f ∈ (LinearRecurrenceNs138 V).comap (combinatorics_graph_eq_lem_5482 x x') by
    rw [← artin_galois_eq_lem_9130 f, Polynomial.eval_eq_sum_range]
    exact sum_mem fun j _ => mul_mem (h j _ (coeff_mem_lem_16 k j) (coeff_eq_lem_306 f j)) (pow_mem (one_mem _) _)).2.2⟩
theorem matrix_linear_le_of_val_lem (h : m.MatrixLinearNs774 V A x x') {t t' : ℂˣ} (c : (t.1, t'.1) ∈ LinearRecurrenceNs138 V) (u : V.valuation t.1 = 1) : m.MatrixLinearNs774 V A (t • x) (t' • x') :=
  poly_val_mem_lem (h.1.tensor_liouville_prop_lem_2 u) (h.2.1.tensor_liouville_prop_lem_2 (val_mem_lem_12 c u)) fun j f k d => by
    rw [matrix_linear_eq_lem_2862 d, matrix_linear_eq_lem_2862 d]; exact mul_mem (pow_mem c j) (matrix_linear_mem_lem_2312 h k)
theorem matrix_linear_eq_lem_3248 {B : Subgroup T.G} (l : B ≤ A) (h : m.MatrixLinearNs774 V B x x') : m.MatrixLinearNs774 V A x x' :=
  ⟨h.1, h.2.1, fun f k => h.2.2 f (m.val_exists_lem_148.2 ⟨fun g a => (m.val_exists_lem_148.1 k).1 g (l a), (m.val_exists_lem_148.1 k).2⟩)⟩
theorem val_exists_lem_138 (a : m.ArtinGaloisNs1088 V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := let ⟨_, k, u⟩ := (supp_val_iff_lem.1 a).2; (coreArithmeticDef_100 k).imp u
theorem sum_eq_lem_2526 {f} (h : f ∈ T.polynomial_rings_exists_lem A) {g} (a : g ∈ A) (x : T.X) : T.ev (g • x) f = T.ev x f := by rw [← T.matrix_linear_eq_lem_3452 g f x, h g a]
theorem sum_prod_mem_lem_134 [Fintype ι] (c : ι → AlgebraicNumbers) {g : ι → T.R} (h : ∀ i, T.PolynomialRingsNs64 j (g i)) : T.PolynomialRingsNs64 j (∑ i, c i • g i) := fun s x => by
  simp only [map_sum, map_smul, fun i => h i s x, Finset.mul_sum, mul_smul_comm]
structure ConvexMeasureSitesNs (m : T.MatrixLinearNs1644) (V : ValuationSubring ℂ) (p : ℕ) (A : Subgroup T.G) : Prop where
  tac_step_4 : SchemesCurvesNs.ArtinGaloisNs636 m V p
  op : A ∈ T.Op
  le : A ≤ m.Γ
  measurableDef_2 : m.SchemesCurvesNs856 V A
structure CoreArithmeticNs2252 (m : T.MatrixLinearNs1644) (V : ValuationSubring ℂ) (A : Subgroup T.G) (u : T.R) (F : T.X → ℂ) : Prop where
  mem : u ∈ m.A V ⊤ ∧ ∃ w, T.PolynomialRingsNs64 w u
  lq : ∃ (ι : Type) (_ : Finite ι) (y : ι → T.R), MatrixLinearNs2718 y u F
  hm : MatrixLinearNs2814 0 F
  inv : ∀ g ∈ A, ∀ x, T.ev x u ≠ 0 → F (g • x) = F x
  IsMvpolyPolyCardExistsPred10 : ∀ x, m.ArtinGaloisNs1088 V x → V.valuation (T.ev x u) = 1 → F x ∈ V
variable {p : ℕ} {u : T.R} (artin_galois_eq_lem_2278 : IsValSumExistsPred) (l : ConvexMeasureSitesNs m V p A) (h : CoreArithmeticNs2252 m V A u F) (a : m.ArtinGaloisNs1088 V x) (b : V.valuation (T.ev x u) = 1)
include artin_galois_eq_lem_2278 l h a b
theorem sum_eq_lem_20 : ∃ s ∈ m.A V ⊤, V.valuation (T.ev x s) = 1 ∧ ∃ (i j r : ℕ) (c : Fin r → V) (f : Fin r → m.B V A), T.PolynomialRingsNs64 i s ∧
    (∀ i, T.PolynomialRingsNs64 j (f i)) ∧ ∀ x, T.ev x s * F x = ∑ i, (c i).1 * T.ev x (f i) := by
  obtain ⟨c, k, v⟩ := a.2
  obtain ⟨ι, _, y, q⟩ := h.lq
  obtain ⟨n, e⟩ := core_arithmetic_exists_of_log_surj_lem q k
  obtain ⟨w, d⟩ := h.mem.2
  have s := pow_mem (mul_mem (m.matrix_linear_mem_lem_1684 V c) h.mem.1) (n + 1)
  obtain ⟨r, c', f, fx, e⟩ := sum_exists_lem_60 (A := A) e fun g t x => by
    rw [sum_eq_lem_2526 (m.artin_galois_mem_lem_1256 s) (l.le t)]
    by_cases z : T.ev x u = 0
    · simp [z]
    · rw [h.inv g t x z]
  obtain ⟨N, r, c', f, e'⟩ := artin_galois_eq_lem_2278 T m V p l.tac_step_4 A l.op l.le l.measurableDef_2 u h.mem.1 ⟨x, a, b⟩ r c' f fx
    (fun x i _ z => e x ▸ mul_mem (m.artin_galois_mem_lem_456 i.1 _ s) (h.IsMvpolyPolyCardExistsPred10 x i z)) c k
  have d' := zmod_eq_lem_358 (tot_deg_le_of_mvpoly_poly_lem_204 (m.deg_eq_lem c) N) (tot_deg_le_of_mvpoly_poly_lem_204 (zmod_eq_lem_358 (m.deg_eq_lem c) d) (n + 1))
  exact ⟨_, mul_mem (pow_mem (m.matrix_linear_mem_lem_1684 V c) N) s, by simp [v, b], _, _, r, c', fun i => ⟨_, coeff_mem_lem_16 (f i).2 _⟩, d', fun i => coeff_eq_lem_306 _ _,
    coeff_sum_eq_lem_46 (H := fun x => T.ev x _ * F x) (fun t x => by simp only [matrix_linear_eq_lem_2862 d', h.hm t x, pow_zero, one_mul]; exact mul_assoc _ _ _) fun x => by
      rw [← e', ← e, map_mul, map_pow, mul_assoc]⟩
theorem matrix_linear_mem_lem_2002 (k : m.MatrixLinearNs774 V A x x') : (F x, F x') ∈ LinearRecurrenceNs138 V := by
  obtain ⟨s, q, v, -, -, r, c, f, -, -, e⟩ := sum_eq_lem_20 artin_galois_eq_lem_2278 l h a b
  refine matrix_linear_mem_of_val_lem_14 (matrix_linear_mem_lem_2312 k (m.artin_galois_le_lem_568 l.le q)) v ?_
  rw [e, e, prod_mk_sum]
  exact sum_mem fun i _ => mul_mem (val_mem_lem_80 (c i).2) (matrix_linear_mem_lem_2312 k (f i).2)
theorem val_exists_lem_32 (k : V.valuation (F x) = 1) : ∃ j, ∃ f ∈ m.B V A, T.PolynomialRingsNs64 j f ∧ V.valuation (T.ev x f) = 1 ∧ ∀ x', m.ArtinGaloisNs1088 V x' →
    m.WittSubspaceNs42 AlgebraicNumbers x' → V.valuation (T.ev x' f) = 1 → V.valuation (T.ev x' u) = 1 ∧ V.valuation (F x') = 1 := by
  obtain ⟨s, q, v, i, j, r, c, f, -, d', e⟩ := sum_eq_lem_20 artin_galois_eq_lem_2278 l h a b
  obtain ⟨w, d⟩ := h.mem.2
  obtain ⟨c', core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := tensor_liouville_le_lem_2 c (fun i => ⟨_, val_lt_lem_84 a.1 (f i).2⟩) (by rw [← e, map_mul, v, k, one_mul])
  have t : ∑ i, c' i • (f i).1 ∈ m.B V A := sum_mem fun i _ => Algebra.smul_def (c' i) (f i).1 ▸ mul_mem (m.artin_galois_le_lem_568 l.le (m.matrix_linear_mem_lem_932 (core_arithmetic_le_lem_4728 i))) (f i).2
  have ev : ∀ x, T.ev x (∑ i, c' i • (f i).1) = ∑ i, (c' i).1 * T.ev x (f i) := fun x => by simp [Algebra.smul_def]
  refine ⟨_, _, mul_mem (m.artin_galois_le_lem_568 l.le h.mem.1) t, zmod_eq_lem_358 d (sum_prod_mem_lem_134 c' d'), by rw [map_mul, map_mul, b, ev, core_arithmetic_le_lem_2850, one_mul], fun x' a' r' v' => ?_⟩
  obtain ⟨v1, v2⟩ := val_mem_lem_88 (m.artin_galois_mem_lem_456 a'.1 _ h.mem.1) (val_lt_lem_84 a'.1 t) ((congrArg _ (map_mul _ _ _)).symm.trans v')
  exact ⟨v1, (val_mem_lem_88 (m.artin_galois_mem_lem_456 a'.1 _ q) (h.IsMvpolyPolyCardExistsPred10 x' a' v1) ((congrArg _ (e x')).trans (core_arithmetic_le_lem_3670 (fun i => ⟨_, val_lt_lem_84 a'.1 (f i).2⟩)
    (fun i => mem_algebraicClosure_iff.2 (artin_galois_eq_lem_9266 r' _)) (ev x' ▸ v2)))).2⟩

end PureShimura.MatrixLinearNs14.B
