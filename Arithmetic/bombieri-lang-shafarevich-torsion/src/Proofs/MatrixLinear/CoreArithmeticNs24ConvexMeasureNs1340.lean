import Proofs.MatrixLinear.UniformBoundsDerivDvd
set_option autoImplicit false

namespace UniformBounds.MatrixLinearNs176.CoreArithmeticNs24
open IntermediateField Set MatrixLinearNs2160.MatrixLinearNs718.J ArtinGaloisNs3042 Submodule
variable {k Ω L S σ τ κ : Type} [Field k] [Field Ω] [Field L] [Field S] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  {O : ValuationSubring L} {φ : O →+* S}
def ConvexMeasureNs1340 (φ : O →+* S) (a : L) (b : S) : Prop := ∃ h, φ ⟨a, h⟩ = b
namespace ConvexMeasureNs1340
variable {a a' : L} {b b' : S}
theorem mul (p : ConvexMeasureNs1340 φ a b) (q : ConvexMeasureNs1340 φ a' b') : ConvexMeasureNs1340 φ (a * a') (b * b') := ⟨mul_mem p.1 q.1, (map_mul φ ⟨a, p.1⟩ ⟨a', q.1⟩).trans (congrArg₂ _ p.2 q.2)⟩
theorem add (p : ConvexMeasureNs1340 φ a b) (q : ConvexMeasureNs1340 φ a' b') : ConvexMeasureNs1340 φ (a + a') (b + b') := ⟨add_mem p.1 q.1, (map_add φ ⟨a, p.1⟩ ⟨a', q.1⟩).trans (congrArg₂ _ p.2 q.2)⟩
theorem pow (p : ConvexMeasureNs1340 φ a b) (n : ℕ) : ConvexMeasureNs1340 φ (a ^ n) (b ^ n) := ⟨pow_mem p.1 n, (map_pow φ ⟨a, p.1⟩ n).trans (congrArg (· ^ n) p.2)⟩
theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 (n : ℕ) : ConvexMeasureNs1340 φ n n := ⟨natCast_mem O n, map_natCast φ n⟩
theorem mvpoly_poly_eq_lem : ConvexMeasureNs1340 φ 1 1 := ⟨one_mem O, map_one φ⟩
theorem sum_prod_mem_of_mvpoly_poly_lem {ι : Type} [Fintype ι] {f : ι → L} {g : ι → S} (h : ∀ i, ConvexMeasureNs1340 φ (f i) (g i)) : ConvexMeasureNs1340 φ (∏ i, f i) (∏ i, g i) :=
  Finset.prod_hom_rel mvpoly_poly_eq_lem fun i _ _ => (h i).mul
theorem det {m : Matrix σ σ L} {m' : Matrix σ σ S} (h : ∀ i j, ConvexMeasureNs1340 φ (m i j) (m' i j)) : ConvexMeasureNs1340 φ m.det m'.det := by
  have e : O.subtype (Matrix.of fun i j => (⟨m i j, (h i j).1⟩ : O)).det = m.det := O.subtype.map_det _
  exact e ▸ ⟨Subtype.property _, (φ.map_det _).trans (congrArg _ (Matrix.ext fun i j => (h i j).2))⟩
variable [IsLocalHom φ]
theorem val (p : ConvexMeasureNs1340 φ a b) (n : b ≠ 0) : O.valuation a = 1 := (O.valuation_eq_one_iff ⟨a, p.1⟩).1 (.of_map φ _ (p.2.trans_ne n).isUnit)
theorem core_arithmetic_eq_lem_90 (p : ConvexMeasureNs1340 φ a b) (n : b ≠ 0) : ConvexMeasureNs1340 φ a⁻¹ b⁻¹ := by
  have m : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, p.val n, inv_one])
  have q := p.mul (⟨m, rfl⟩ : ConvexMeasureNs1340 φ a⁻¹ _)
  rw [mul_inv_cancel₀ ((Valuation.ne_zero_iff _).1 ((p.val n).trans_ne one_ne_zero))] at q
  exact ⟨m, eq_inv_of_mul_eq_one_right (q.2.symm.trans (map_one φ))⟩
theorem sum_ne_zero_of_abs_lem (p : ConvexMeasureNs1340 φ a b) (h : O.valuation (a' - a) < 1) : ConvexMeasureNs1340 φ a' b := by
  have m := (O.valuation_le_one_iff _).1 h.le
  simpa using add (⟨m, by_contra fun n => h.ne (val ⟨m, rfl⟩ n)⟩ : ConvexMeasureNs1340 φ (a' - a) 0) p
end ConvexMeasureNs1340

theorem core_arithmetic_eq_lem_17920 (e : κ ↪ σ) (m : Matrix σ σ S) (h : ∀ a, ∀ b ∉ range e, m a b = if a = b then 1 else 0) : m.det = (m.submatrix e e).det := by
  classical
  rw [Matrix.twoBlockTriangular_det' m (· ∈ range e) fun i p j q => (h i j q).trans (ite_eq_right fun z : i = j => q (z ▸ p)),
    show Matrix.toSquareBlockProp m (fun i => ¬ i ∈ range e) = 1 from Matrix.ext fun a b => (h _ _ b.2).trans (if_congr Subtype.ext_iff.symm rfl rfl),
    Matrix.det_one, mul_one]
  let := Subtype.fintype (· ∈ range e)
  exact (Matrix.det_submatrix_equiv_self (Equiv.ofInjective e e.2) (Matrix.toSquareBlockProp m (· ∈ range e))).symm
variable [Algebra Ω L] {D : κ → Derivation Ω L L}
theorem card_eq_lem_18 (μ : L) (ξ : κ → L) : deriv_dvd_lem (D ·) (fun o => μ * o.elim 1 ξ) = μ ^ (Fintype.card κ + 1) * IsDerivExistsPred14 D ξ := by
  have e : deriv_dvd_lem (D ·) (·.elim 1 ξ) = IsDerivExistsPred14 D ξ := core_arithmetic_eq_lem_17920 .some _ fun a b n => by
    cases b with
    | none => cases a <;> simp
    | some b => exact (n ⟨b, rfl⟩).elim
  rw [← e, ← Fintype.card_option, deriv_dvd_lem, deriv_dvd_lem, ← Matrix.det_smul]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (·.elim 0 fun a => D a μ / μ) none rfl fun a b => ?_
  cases a with
  | none => simp
  | some a =>
    simp only [Matrix.of_apply, Option.elim_some, Option.elim_none, Matrix.smul_apply, Derivation.leibniz, smul_eq_mul]
    rw [← mul_assoc, div_mul_cancel_of_imp fun z => by rw [z, map_zero], mul_comm (D a μ)]
section
variable {m : ℕ} {g : L} {γ γ' : O.ValueGroup}
theorem matrix_linear_eq_of_mvpoly_poly_lem_4 (h : ArtinGaloisNs1958 D O m g γ) (a : L) (l : O.valuation a * γ ≤ γ') : ArtinGaloisNs1958 D O m (a * g) γ' := h.imp fun _ u => ⟨u.1, (map_mul _ _ _).trans_le
  ((mul_le_mul_right u.2 _).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left l _)))⟩
theorem core_arithmetic_eq_lem_10570 (h : ArtinGaloisNs1958 D O m g γ) {a : L} (l : a ∈ O) : ArtinGaloisNs1958 D O m (a * g) γ := matrix_linear_eq_of_mvpoly_poly_lem_4 h a (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 l))
theorem artin_galois_le_of_submodule_sum_lem (h : ArtinGaloisNs1958 D O m g γ) (o : Over Ω O) : ∀ g' ∈ span Ω {g}, ArtinGaloisNs1958 D O m g' γ := fun _ p =>
  (mem_span_singleton.1 p).elim fun c e => e ▸ (Algebra.smul_def c g).symm ▸ core_arithmetic_eq_lem_10570 h (o c)
theorem polynomial_rings_prop_of_matrix_det_lem_6 {D' : κ → Derivation Ω L L} {J : L} (c : ∀ v, IsDerivExistsPred14 D' v = J * IsDerivExistsPred14 D v) : ArtinGaloisNs1958 D' O m g γ ↔ ArtinGaloisNs1958 D O m g (γ * O.valuation J ^ m) :=
  exists_congr fun v => and_congr_right fun _ => by rw [c, map_mul, mul_pow, mul_assoc]
variable [CharZero Ω] (val_exists_lem_172 : IsCardValIffPred) {y : κ → L} (f : ArtinGaloisNs1316 y D) (d : MatrixLinearRingNs4 Ω O)
include val_exists_lem_172 f d
theorem card_eq_lem_314 {x : Option κ → L} (h : ∀ o, ArtinGaloisNs1958 D O m (x o) γ) : ArtinGaloisNs1958 D O ((Fintype.card κ + 1) * m + 1) (deriv_dvd_lem (D ·) x) (γ ^ (Fintype.card κ + 1)) := by
  obtain ⟨o, IsMatrixLinearLePred76⟩ := Finite.exists_max fun o => O.valuation (x o)
  have e : x ∘ Equiv.swap none o = fun b => x o * b.elim 1 fun a => x (Equiv.swap none o (some a)) / x o := funext fun b => by
    cases b with
    | none => simp
    | some a => exact (mul_div_cancel_of_imp' fun z => (Valuation.zero_iff _).1 (le_zero_iff.1 ((IsMatrixLinearLePred76 _).trans_eq (by rw [z, map_zero])))).symm
  have q : deriv_dvd_lem (D ·) x = (Equiv.Perm.sign (Equiv.swap none o) : ℤ) * deriv_dvd_lem (D ·) (x ∘ Equiv.swap none o) :=
    (congrArg Matrix.det (Matrix.ext fun a b => by simp)).trans (Matrix.det_permute' (Equiv.swap none o) _)
  rw [q, e, card_eq_lem_18, ← mul_one (γ ^ _)]
  refine core_arithmetic_eq_lem_10570 (((val_exists_lem_172 Ω L f.fg κ y D f O d).2.2 _ _ _ ((h o).imp fun _ u => ⟨u.1, ?_⟩)).2.1 1 _ 1 ⟨_, fun a => (O.valuation_le_one_iff _).1
    ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ (IsMatrixLinearLePred76 _) zero_le)), by rw [one_mul, pow_one]⟩) (intCast_mem O _)
  rw [map_pow, pow_mul', ← mul_pow]
  exact pow_le_pow_left' u.2 _
omit [Fintype κ] val_exists_lem_172 d in
theorem norm_ne_zero_of_deriv_inj_lem : FiniteDimensional (adjoin Ω (range y)) L ∧ Algebra.IsSeparable (adjoin Ω (range y)) L := by
  have := f.tb.isAlgebraic_field
  have := fg_top_iff.1 f.fg
  have := Algebra.EssFiniteType.of_comp Ω (adjoin Ω (range y)) L
  exact ⟨Algebra.finite_of_essFiniteType_of_isAlgebraic, inferInstance⟩
theorem artin_galois_exists_lem_16 {i : κ} (v : IsMvpolyPolyValNeZeroPred Ω O y i) (u : MatrixLinearNs1134 O (y i)) (h : ArtinGaloisNs1958 D O 1 g (O.valuation (y i)⁻¹)) : y i * g ∈ O := by
  rw [(val_exists_lem_172 Ω L f.fg κ y D f O d).2.1 y i _ _ _ v u, show IsDerivExistsPred14 D y = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_inv₀,
    le_inv_mul_iff₀ ((Valuation.pos_iff _).2 u.1), map_one, one_pow, ← map_mul] at h
  exact (O.valuation_le_one_iff _).1 h
end

theorem mvpoly_poly_exists_of_ideal_prime_lem {ι : Type} [Algebra k L] (N : Set L) (N' : Submodule k L) (gen : ∀ A ∈ N, ∀ ξ : κ → L, (∀ o : Option κ, (A * ∏ a, ξ a) * o.elim 1 ξ ∈ N) → A * IsDerivExistsPred14 D ξ ∈ N')
    {x : ι → L} {ρ : L} {c : ℕ} (h : ∀ g ∈ coreArithmeticDef_62 k x ^ (c + Fintype.card κ + 1), ρ * g ∈ N) : ∀ g ∈ ArtinGaloisNs2734 k (D ·) x * coreArithmeticDef_62 k x ^ c, ρ * g ∈ N' := by
  refine (mul_le (P := N'.comap (LinearMap.mulLeft k ρ))).2 fun a p b q =>
    (span_le (p := (N'.comap (LinearMap.mulLeft k ρ)).comap (LinearMap.mulRight k b))).2 (range_subset_iff.2 fun I => ?_) p
  show ρ * (deriv_dvd_lem (D ·) (x ∘ I) * b) ∈ N'
  have mm : ∀ (J : κ → ι) o, ρ * (b * (∏ a, x (J a)) * x o) ∈ N := fun J o => h _ (by
    rw [pow_succ, pow_add, ← Finset.card_univ, ← Finset.prod_const]
    exact mul_mem_mul (mul_mem_mul q (Finset.prod_hom_rel (r := fun a (U : Submodule k L) => a ∈ U) (one_le.1 le_rfl)
      fun a _ _ => mul_mem_mul (subset_span ⟨J a, rfl⟩))) (subset_span ⟨o, rfl⟩))
  by_cases z : x (I none) = 0
  · rw [show deriv_dvd_lem (D ·) (x ∘ I) = 0 from Matrix.det_eq_zero_of_column_eq_zero none fun a => by cases a <;> simp [z], zero_mul, mul_zero]
    exact zero_mem _
  obtain ⟨ξ, e⟩ : ∃ ξ : κ → L, ∀ o, x (I o) = x (I none) * o.elim 1 ξ :=
    ⟨fun a => x (I (some a)) / x (I none), Option.forall.2 ⟨(mul_one _).symm, fun a => (mul_div_cancel₀ _ z).symm⟩⟩
  rw [show x ∘ I = _ from funext e, card_eq_lem_18]
  convert gen _ (mm (fun _ => I none) (I none)) ξ fun o => ?_ using 1
  · rw [Finset.prod_const, Finset.card_univ]
    ring
  · convert mm (fun a => I (some a)) (I o) using 1
    rw [e o, Finset.prod_congr rfl fun a _ => e (some a), Finset.prod_mul_distrib]
    simp only [Option.elim_some]
    ring

variable [Algebra k L] [Algebra k S]
theorem IsAbsExistsPred156 (c : ∀ c : k, ConvexMeasureNs1340 φ (algebraMap k L c) (algebraMap k S c)) {M : Submodule k L} (f : M.FG) {π : L} (h : ∀ g ∈ M, π * g ∈ O) :
    ∃ N : Submodule k S, N.FG ∧ ∀ b, b ∈ N ↔ ∃ g ∈ M, ConvexMeasureNs1340 φ (π * g) b := by
  have := Module.Finite.iff_fg.2 f
  let ψ : M →ₗ[k] S := ⟨⟨fun g => φ ⟨_, h g g.2⟩, fun a b => (congrArg φ (Subtype.ext (mul_add π _ _))).trans (map_add φ _ _)⟩, fun a g =>
    (congrArg φ (Subtype.ext ((mul_smul_comm a π g.1).trans (Algebra.smul_def _ _)))).trans (((c a).mul ⟨h g g.2, rfl⟩).2.trans (Algebra.smul_def _ _).symm)⟩
  exact ⟨LinearMap.range ψ, Module.Finite.iff_fg.1 inferInstance, fun b => ⟨fun ⟨g, e⟩ => ⟨g, g.2, _, e⟩, fun ⟨g, m, _, e⟩ => ⟨⟨g, m⟩, e⟩⟩⟩
variable (k φ) in
def IsValProdExistsPred4 (i : σ) : Prop := ∀ (u : σ → L) E (w : {j // j ≠ i} → S) Δ, ArtinGaloisNs1316 (k := k) u E → IsMvpolyPolyValNeZeroPred k O u i → MatrixLinearNs1134 O (u i) → (∀ j, ConvexMeasureNs1340 φ (u j.1) (w j)) → ArtinGaloisNs1316 (k := k) w Δ →
  ∀ g η A h r, ConvexMeasureNs1340 φ g (A * ∏ j, h j) → ConvexMeasureNs1340 φ (u i * η) (A ^ (r + 1) * (∏ j, h j) ^ r * IsDerivExistsPred14 Δ h) → ∃ m, ConvexMeasureNs1340 φ (u i * m) (A * IsDerivExistsPred14 Δ h) ∧
    ∀ U, MatrixLinearRingNs4 k U → ∀ a, ∀ β ≠ (0 : L), ArtinGaloisNs1958 E U a g (U.valuation β) → ArtinGaloisNs1958 E U ((r + 1) * a + 1) η (U.valuation β ^ (r + 1)) → ArtinGaloisNs1958 E U (a + 1) m (U.valuation β)

theorem matrix_linear_prop_of_surj_lem_4 [CharZero k] [Algebra k Ω] [IsScalarTower k Ω L] (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (val_exists_lem_172 : IsCardValIffPred) (rel : MvpolyPolyStruct108) (log : IsPolynomialRingsEqPred1598) {t : τ → Ω} {y : κ → L} {i : τ}
    {s : {j // j ≠ i} → S} {y' : κ → S} {Δ : κ → Derivation (adjoin k (range s)) S S} (artin_galois_prop_of_surj_lem_2 : IsValProdExistsPred4 k φ (.inl i : τ ⊕ κ)) (fg : ArtinGaloisNs k L)
    (val_iff_lem_160 : IsMvpolyPolyValNeZeroPred k O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i)) (mvpoly_poly_ideal_mem_lem_34 : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : k, ConvexMeasureNs1340 φ (algebraMap k L c) (algebraMap k S c))
    (hs : ∀ j, ConvexMeasureNs1340 φ (algebraMap Ω L (t j.1)) (s j)) (hy : ∀ j, ConvexMeasureNs1340 φ (y j) (y' j)) (f : ArtinGaloisNs1316 y D) (f' : ArtinGaloisNs1316 y' Δ) {γ : ∀ U : ValuationSubring L, U.ValueGroup}
    (h_det_ne_zero_hyp_26 : ∀ U, γ U ≠ 0) {ι : Type} {x : ι → S} {ρ : S} {w c : ℕ} (h : ∀ b ∈ coreArithmeticDef_62 k x ^ (c + Fintype.card κ + 1), ρ * b ∈ φ '' {g | ArtinGaloisNs636 D w γ g.1}) :
    ∀ b ∈ ArtinGaloisNs2734 k (Δ ·) x * coreArithmeticDef_62 k x ^ c, ρ * b ∈ φ '' {g | ArtinGaloisNs636 D (w + 1) γ g.1} := by
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := charZero_of_injective_algebraMap (algebraMap k S).injective
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  have matrix_linear_eventually_lem_124 : ∀ U : ValuationSubring L, MatrixLinearRingNs4 Ω U → Over k U := fun U d c => IsScalarTower.algebraMap_apply k Ω L c ▸ d.2 _
  refine mvpoly_poly_exists_of_ideal_prime_lem _ ⟨⟨⟨φ '' {g | ArtinGaloisNs636 D (w + 1) γ g.1}, ?_⟩, 0, fun U _ => ⟨0, fun _ => zero_mem U, (map_zero _).trans_le zero_le⟩, map_zero φ⟩, ?_⟩ ?_ h
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a + b, fun U d => ((val_exists_lem_172 Ω L f.fg κ y D f U d).2.2 _ _ _ (p U d)).1 _ (q U d), map_add φ a b⟩
  · rintro a _ ⟨b, q, rfl⟩
    exact ⟨⟨_, (cs a).1⟩ * b, fun U d => core_arithmetic_eq_lem_10570 (q U d) (matrix_linear_eventually_lem_124 U d a), by rw [map_mul, (cs a).2, Algebra.smul_def]⟩
  rintro _ ⟨g₁, G₁, rfl⟩ ξ H
  choose g G hg using H
  generalize hz : Sum.elim (algebraMap Ω L ∘ t) y = z at val_iff_lem_160
  have matrix_linear_mem_lem_1776 : ∀ j, z (.inl j) = algebraMap Ω L (t j) := fun _ => hz ▸ rfl
  obtain ⟨-, matrix_linear_mem_lem_1936, ⟨π, un⟩, up, -, matrixLinearDef_666⟩ := val_abs_ne_zero_lem_4 k L fg _ O z _ val_iff_lem_160
  obtain ⟨D₀, f₀⟩ := (matrixLinearDef_1116 k L fg _ z val_iff_lem_160.1).1.exists
  obtain ⟨E, artinGaloisDef_1418⟩ := (matrixLinearDef_1116 k L fg _ _ (up π un).1).1.exists
  obtain ⟨ConvexMeasureNs1902, val_lt_lem_128⟩ := (matrixLinearDef_1116 k L fg _ z val_iff_lem_160.1).2 _ E artinGaloisDef_1418
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : {j : τ ⊕ κ // j ≠ .inl i} → S, ∀ j, ConvexMeasureNs1340 φ (z j.1) (v j) := ⟨_, fun j => ⟨matrix_linear_mem_lem_1936 j.1, rfl⟩⟩
  obtain ⟨IsCoreArithmeticEqPred1338, tb⟩ := matrixLinearDef_666 S φ v mvpoly_poly_ideal_mem_lem_34 lo cs core_arithmetic_eq_lem_15176
  obtain ⟨Γ, h_eq_hyp_7650⟩ := (matrixLinearDef_1116 k S IsCoreArithmeticEqPred1338 _ v tb).1.exists
  obtain ⟨⟨e, e0, ε⟩, matrixLinearDef_900⟩ := log k L fg _ z D₀ f₀ O _ π E val_iff_lem_160 un artinGaloisDef_1418
  obtain ⟨r1, r2⟩ := rel k Ω L _ κ z D₀ D .inr f₀ (hz ▸ f) (Sum.forall.2 ⟨fun j _ => ⟨_, (matrix_linear_mem_lem_1776 j).symm⟩, fun a n => (n ⟨a, rfl⟩).elim⟩)
  let n : κ ↪ {j : τ ⊕ κ // j ≠ .inl i} := ⟨fun a => ⟨.inr a, Sum.inr_ne_inl⟩, fun _ _ q => Sum.inr_injective (congrArg Subtype.val q)⟩
  have matrix_deriv_coeff_eq_lem : ∀ P : {j : τ ⊕ κ // j ≠ .inl i} → Prop, (∀ j q, P ⟨.inl j, q⟩) → ∀ j ∉ range n, P j := fun P p =>
    Subtype.forall.2 (Sum.forall.2 ⟨fun j q _ => p j q, fun a _ q => (q ⟨a, rfl⟩).elim⟩)
  have polynomial_rings_eq_of_mvpoly_poly_lem_408 : v ∘ n = y' := funext fun a => by
    subst hz
    exact (core_arithmetic_eq_lem_15176 (n a)).2.symm.trans (hy a).2
  have matrix_linear_le_lem_238 := (rel k _ S _ κ v Γ Δ n h_eq_hyp_7650 (polynomial_rings_eq_of_mvpoly_poly_lem_408 ▸ f') (matrix_deriv_coeff_eq_lem _ fun j q => ⟨⟨_, subset_adjoin k _ ⟨⟨j, fun p => q (congrArg _ p)⟩, rfl⟩⟩, by
    subst hz
    exact (hs _).2.symm.trans (core_arithmetic_eq_lem_15176 ⟨.inl j, q⟩).2⟩)).1
  have core_arithmetic_eq_lem_9530 : ConvexMeasureNs1340 φ (deriv_dvd_lem (D ·) fun o => (g o).1) ((φ g₁ * ∏ a, ξ a) ^ (Fintype.card κ + 1) * IsDerivExistsPred14 Δ ξ) := card_eq_lem_18 (D := Δ) _ ξ ▸ ConvexMeasureNs1340.det
    (Option.forall.2 ⟨fun o => ⟨_, hg o⟩, fun a o => show ConvexMeasureNs1340 φ (D a (g o).1) (Δ a _) from r1 a (g o).1 ▸ (matrixLinearDef_900 S φ v Γ lo cs core_arithmetic_eq_lem_15176 h_eq_hyp_7650 (n a) (g o)).imp fun _ q =>
      q.trans ((matrix_linear_le_lem_238 a _).trans (congrArg _ (hg o)))⟩)
  obtain ⟨T, T', b, hT, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ : ∃ (T : Ω) (T' : S) (b : _ → S), ConvexMeasureNs1340 φ (algebraMap Ω L T) T' ∧ ∏ j, b j = T' * ∏ a, ξ a ∧ IsDerivExistsPred14 Γ b = IsDerivExistsPred14 Δ ξ := by
    refine ⟨∏ j : {j : τ ⊕ κ // j ≠ .inl i}, Sum.elim t (fun _ => 1) j.1, _, fun j => Sum.elim (fun _ => v j) (fun _ => (1 : S)) j.1 * Sum.elim (fun _ => (1 : S)) ξ j.1,
      ?_, Finset.prod_mul_distrib.trans (congrArg _
      (Fintype.prod_of_injective n n.2 _ _ (matrix_deriv_coeff_eq_lem _ fun _ _ => rfl) fun _ => rfl).symm), (core_arithmetic_eq_lem_17920 n _ fun a => matrix_deriv_coeff_eq_lem _ fun j q => ?_).trans
        (congrArg _ (Matrix.ext fun a a' => (matrix_linear_le_lem_238 a _).trans (congrArg _ (one_mul _))))⟩
    · rw [map_prod]
      exact ConvexMeasureNs1340.sum_prod_mem_of_mvpoly_poly_lem (Subtype.forall.2 (Sum.forall.2 ⟨fun j q => show ConvexMeasureNs1340 φ (algebraMap Ω L (t j)) _ from matrix_linear_mem_lem_1776 j ▸ core_arithmetic_eq_lem_15176 ⟨.inl j, q⟩,
        fun a _ => show ConvexMeasureNs1340 φ (algebraMap Ω L 1) 1 from (map_one (algebraMap Ω L)).symm ▸ ConvexMeasureNs1340.mvpoly_poly_eq_lem⟩))
    · exact (congrArg (Γ a) (mul_one _)).trans (h_eq_hyp_7650.dual a _)
  have coreArithmeticDef_1410 : (e : S) ≠ 0 := Nat.cast_ne_zero.2 e0.ne'
  have re := (ConvexMeasureNs1340.polynomial_rings_eq_of_mvpoly_poly_lem_4 (φ := φ) e).sum_ne_zero_of_abs_lem ε
  have t0 := val_iff_lem_160.1.1.ne_zero (.inl i)
  rw [matrix_linear_mem_lem_1776] at re t0
  have h_eq_hyp_7036 := Function.update_self (β := fun _ => L) (.inl i) π z
  obtain ⟨m, hm, am⟩ := artin_galois_prop_of_surj_lem_2 _ E v Γ artinGaloisDef_1418 (up π un) (h_eq_hyp_7036.symm ▸ un) (fun j => (Function.update_of_ne j.2 π z).symm ▸ core_arithmetic_eq_lem_15176 j) h_eq_hyp_7650 (algebraMap Ω L T * (g none).1)
    (IsDerivExistsPred14 E z * algebraMap Ω L ((e : Ω)⁻¹ * T ^ (Fintype.card κ + 1) / t i) * ((deriv_dvd_lem (D ·) fun o => (g o).1) * g₁.1)) (φ g₁) b (Fintype.card κ + 1)
    (by
      convert hT.mul ⟨_, hg none⟩ using 1
      rw [mvpoly_poly_eq_lem_1986, Option.elim_none]
      ring) (by
      convert (((ConvexMeasureNs1340.polynomial_rings_eq_of_mvpoly_poly_lem_4 e).core_arithmetic_eq_lem_90 coreArithmeticDef_1410).mul re).mul ((hT.pow (Fintype.card κ + 1)).mul (core_arithmetic_eq_lem_9530.mul ⟨g₁.2, rfl⟩)) using 1
      · rw [h_eq_hyp_7036, map_div₀, map_mul, map_inv₀, map_natCast, map_pow]
        ring
      · rw [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, inv_mul_cancel₀ coreArithmeticDef_1410]
        ring)
  rw [h_eq_hyp_7036, polynomial_rings_eq_lem_4406] at hm
  have q : ConvexMeasureNs1340 φ ((IsDerivExistsPred14 E z)⁻¹ * algebraMap Ω L (e * t i) * m) (φ g₁ * IsDerivExistsPred14 Δ ξ) := by
    convert ((ConvexMeasureNs1340.polynomial_rings_eq_of_mvpoly_poly_lem_4 e).mul (re.core_arithmetic_eq_lem_90 coreArithmeticDef_1410)).mul hm using 1
    · rw [map_mul, map_natCast]
      have := un.1
      field_simp
    · rw [mul_inv_cancel₀ coreArithmeticDef_1410, one_mul]
  refine ⟨⟨_, q.1⟩, fun U d => ?_, q.2⟩
  obtain ⟨β, hβ⟩ := U.valuation_surjective (γ U)
  have ideal_zmod_eventually_lem := (Valuation.ne_zero_iff U.valuation).2 ConvexMeasureNs1902
  have l : ∀ a, U.valuation (algebraMap Ω L a) ≤ 1 := fun a => (U.valuation_le_one_iff _).2 (d.2 a)
  have eβ : U.valuation (β / IsDerivExistsPred14 E z ^ w) * U.valuation (IsDerivExistsPred14 E z) ^ w = γ U := by rw [map_div₀, map_pow, hβ, div_mul_cancel₀ _ (pow_ne_zero _ ideal_zmod_eventually_lem)]
  have A := am U ⟨d.1, matrix_linear_eventually_lem_124 U d⟩ w (β / IsDerivExistsPred14 E z ^ w) (div_ne_zero ((Valuation.ne_zero_iff _).1 (hβ.trans_ne (h_det_ne_zero_hyp_26 U))) (pow_ne_zero _ ConvexMeasureNs1902))
  rw [polynomial_rings_prop_of_matrix_det_lem_6 (val_lt_lem_128 D₀ f₀), polynomial_rings_prop_of_matrix_det_lem_6 (val_lt_lem_128 D₀ f₀), polynomial_rings_prop_of_matrix_det_lem_6 (val_lt_lem_128 D₀ f₀), r2 U d, r2 U d, r2 U d, pow_succ _ w, pow_succ _ (_ * w), pow_mul', ← mul_assoc (U.valuation _ ^ _), ← mul_assoc (U.valuation _), ← mul_pow, eβ,
    Nat.succ_mul, add_right_comm] at A
  refine matrix_linear_eq_of_mvpoly_poly_lem_4 (A (core_arithmetic_eq_lem_10570 (G none U d) (d.2 T)) (matrix_linear_eq_of_mvpoly_poly_lem_4 (((val_exists_lem_172 Ω L f.fg κ y D f U d).2.2 _ _ _ (card_eq_lem_314 val_exists_lem_172 f d fun o => G o U d)).2.1 _ _ _ (G₁ U d)) _ ?_)) _ ?_
  · rw [← pow_succ, mul_comm, map_mul]
    exact mul_le_mul_right (mul_le_of_le_one_right' (l _)) _
  · rw [map_mul, map_inv₀, mul_right_comm, mul_comm (γ U), inv_mul_cancel_left₀ ideal_zmod_eventually_lem]
    exact mul_le_of_le_one_right' (l _)

end UniformBounds.MatrixLinearNs176.CoreArithmeticNs24
