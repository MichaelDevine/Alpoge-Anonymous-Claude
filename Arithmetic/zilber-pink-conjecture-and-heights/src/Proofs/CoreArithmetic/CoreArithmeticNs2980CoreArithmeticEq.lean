import Proofs.CoreArithmetic.CoreArithmeticNs2980PolynomialRings692

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
open Matrix PolynomialRingsNs280
open L (MatrixLinearNs2814)
open PolynomialRingsNs1684 (ConvexMeasureSitesNs matrixMatrixDef_106 CoreArithmeticNs3878)
theorem core_arithmetic_eq_lem_24858 {G : Type} [Group G] {t x : G} (c : Commute x t) (g A B : G) :
    B * (((t * g)⁻¹ * (A * B))⁻¹ * (g⁻¹ * x * g) * ((t * g)⁻¹ * (A * B))) * B⁻¹ = A⁻¹ * x * A := by
  conv_rhs => rw [← c.symm.mul_inv_cancel]
  group
theorem core_arithmetic_eq_lem_3506 {G : Type} [Group G] {t x : G} (c : Commute x t) (g s y : G) :
    g⁻¹ * (s * x) * g * (g⁻¹ * (t * y) * g) = g⁻¹ * (s * t * (x * y)) * g := by
  rw [mul_assoc s t, ← mul_assoc t, ← c.eq]; group
theorem inj_eq_lem_188 {ι β : Type} {A : Set ι} {S : Set β} (R : ι → β → Prop) (h : ∀ i ∈ A, ∃ η ∈ S, R i η)
    (u : ∀ i ∈ A, ∀ j ∈ A, ∀ η, R i η → R j η → i = j) : A.encard ≤ S.encard := by
  choose f a b using h
  exact Function.Embedding.encard_le ⟨fun i => ⟨f i i.2, a _ _⟩, fun i j e => Subtype.ext (u _ i.2 _ j.2 _ (b _ _) 
    ((show f i i.2 = f j j.2 from congrArg Subtype.val e) ▸ b j j.2))⟩
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [hp : Fact p.Prime] (e : ConvexMeasureNs1330 D C p)
def PolynomialRingsNs988 (γ θ η : U D.n p) : Prop := η.1 ∈ e.IsAbsExistsPred234 ∧ Commute η γ ∧ Commute η θ
structure ArtinGaloisNs2300 (P : ArtinGaloisNs1088 e) (γ θ g : U D.n p) (N N₁ : ℕ) : Prop where
  bs : ∃ b, ComplexAnalyticNs18 P b γ.1
  mvpolyPolyDef_720 : θ.1 ∈ MatrixLinearNs806 D p ∧ PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 θ.1) ∧ Commute γ θ
  hg : MatrixLinearNs2814 D.L g.1 ∧ LinearRecurrenceNs14 N₁ g ∧ (∀ q, CoreArithmeticNs816 q 1 (g⁻¹ * γ * g).1) ∧ LinearRecurrenceNs14 N (g⁻¹ * θ * g)
def ArtinGaloisNs2926 (c : ℕ) : Prop := ∀ P γ θ g N N₁ (T : Subgroup (U D.n p)), ArtinGaloisNs2300 e P γ θ g N N₁ →
  (∀ t ∈ T, MatrixLinearNs2814 D.L t.1 ∧ LinearRecurrenceNs14 N₁ t ∧ ∀ η, η = θ ∨ PolynomialRingsNs988 e γ θ η → Commute η t) → ∀ (ι : Type) (s : Finset ι) (t : ι → U D.n p),
    (∀ i ∈ s, t i ∈ T) → (N * p) ^ c < s.card → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ LinearRecurrenceNs14 1 (g⁻¹ * ((t i)⁻¹ * t j) * g)
theorem core_arithmetic_eq_lem_12590 {k : U D.n p} (h : k.1 ∈ matrix_linear_exists_lem_1216 D p 3) : LinearRecurrenceNs14 1 k := core_arithmetic_iff_lem_510.2 fun q => coe_units_inv k ▸ core_arithmetic_mem_lem_518 h q
omit hp in
theorem card_le_of_mvpoly_poly_lem_20 (grp : IsMatrixLinearExistsPred648) (red : IsArtinGaloisExistsPred504) (rat : MvpolyPolyAnalyticStruct4) (sum_le_of_card_lem_18 : IsCardExistsPred116) (core_arithmetic_eq_lem_1532 : IsPolynomialRingsEventuallyPred20) (gen : IsPrimeExistsPred68) : IsPrimePrimeExistsPred fun e c => ArtinGaloisNs2926 e c := fun D C g₀ IsCoreArithmeticExistsPred526 => by
  obtain ⟨N₀, 𝒮, n0, gen⟩ := gen D
  obtain ⟨c1, -, grp⟩ := grp D C g₀ IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, red⟩ := red D C g₀ IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, rat⟩ := rat D C g₀ IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, sum_le_of_card_lem_18⟩ := sum_le_of_card_lem_18 (N₀ * 1 * N₀) D C g₀ IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_290, -, core_arithmetic_eq_lem_1532⟩ := core_arithmetic_eq_lem_1532 D C g₀ IsCoreArithmeticExistsPred526
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + 2 * combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + 𝒮.card + 3 * N₀ ^ 4 + 3 * N₀ ^ 2 + 3, by omega,
    fun p hp e eg hc P γ θ g N N₁ T ⟨⟨b, bs⟩, mvpolyPolyDef_720, hg⟩ hT ι s t ht l => by_contra fun no => ?_⟩
  classical
  replace no : ∀ i ∈ s, ∀ j ∈ s, LinearRecurrenceNs14 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) → i = j := fun i a j b c => by_contra fun d => no ⟨i, a, j, b, d, c⟩
  obtain ⟨gp, ga, -⟩ := grp p e eg (by omega)
  obtain ⟨g1, gi⟩ := gp _ (.inl (.inr rfl))
  have r2 := fun P Q => ((red p e eg (by omega)).2.1 P Q).2
  have h_step_hyp_51718 := core_arithmetic_eq_of_prime_lem_114 hp.out hg.2.1 (core_arithmetic_eq_lem_12590 bs.2.2.2.1) hg.2.2.1
  have h_step_hyp_17528 : PolynomialRingsNs988 e γ θ γ := ⟨matrix_mem_lem_252 bs.2.2.2.1, .refl _, mvpolyPolyDef_720.2.2⟩
  let S : Submonoid (U D.n p) :=
    { carrier := {η | PolynomialRingsNs988 e γ θ η ∧ PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 η.1) ∧ ∃ t ∈ T, LinearRecurrenceNs14 1 (g⁻¹ * (t * η) * g)}
      mul_mem' := fun ⟨a, b, t, c, d⟩ ⟨a', b', t', c', d'⟩ => ⟨⟨(gi _ a.1).2.2 _ a'.1, a.2.1.mul_left a'.2.1, a.2.2.mul_left a'.2.2⟩,
        (r2 _ _ b').2.1 _ (.inl (core_arithmetic_eq_lem_19172 (P := P) _ _ ▸ (r2 _ _ b).2.2 _ (ga a'.1))), _, T.mul_mem c c',
        (d.mul d').convexMeasureDef_16 (core_arithmetic_eq_lem_3506 ((hT _ c').2.2 _ (.inr a)) _ _ _)⟩
      one_mem' := ⟨⟨g1, .one_left _, .one_left _⟩, (core_arithmetic_eq_lem_14808 (P := P)).symm ▸ (r2 _ _ mvpolyPolyDef_720.2.1).2.1 _ (.inl (r2 _ _ mvpolyPolyDef_720.2.1).1), 1, T.one_mem,
        (h_step_hyp_51718.pow 0).convexMeasureDef_16 (by group)⟩ }
  have hS := core_arithmetic_eq_lem_1532 p e eg (by omega) P b γ (S.map (Units.coeHom _)) (N₁ * (N₁ * 1 * N₁)) bs (by
    rintro _ ⟨η, ⟨a, b, t, c, d⟩, rfl⟩
    exact ⟨a.1, b, congrArg Units.val a.2.1, ((hT t c).2.1.core_arithmetic_eq_lem_90.mul ((hg.2.1.mul d).mul hg.2.1.core_arithmetic_eq_lem_90)).convexMeasureDef_16 (y := η) (by group)⟩)
  rw [Submonoid.coe_map, Units.coeHom_injective.encard_image, ← Nat.cast_pow] at hS
  have : ∀ i ∈ s, ∃ B ∈ 𝒮, ∃ A : U D.n p, A.1 ∈ MatrixLinearNs806 D p ∧ ∀ B' : (CoreArithmeticNs1920 D.n ℚ)ˣ, B'.1 = B → LinearRecurrenceNs14 1 ((t i * g)⁻¹ * (A * artin_galois_le_lem_2710 p B')) := fun i m => by
    obtain ⟨B, a, d, α, k, h⟩ := gen p _ (t i * g).1 hp.out ⟨Units.isUnit _, (hT _ (ht i m)).1.mul hg.1⟩ ((hT _ (ht i m)).2.1.mul hg.2.1)
    refine ⟨B, a, ⟨_, _, K.core_arithmetic_eq_lem_19198 k, K.core_arithmetic_eq_lem_19636 k⟩, K.prime_mem_lem_40 k, ?_⟩
    rintro B rfl
    rwa [← coe_units_inv, matrix_eq_lem_1392] at h
  choose! f f1 A a1 a2 using this
  have := PureShimura.CoreArithmeticNs2980.mvpoly_poly_val_le_lem s (fun i j => ∃ η ∈ S, LinearRecurrenceNs14 1 (g⁻¹ * ((t i)⁻¹ * η * t j) * g))
    (B := 𝒮.card * (3 * N₀ ^ 2 * (N₀ * N * N₀) * p) ^ combinatoricsGraphDef_634) (fun s' matrixLinearDef_1370 l => ?_) fun j _ =>
    ⟨(inj_eq_lem_188 _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.mul d.core_arithmetic_eq_lem_90).convexMeasureDef_16 (by group))).trans hS,
      (inj_eq_lem_188 _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.core_arithmetic_eq_lem_90.mul d).convexMeasureDef_16 (by group))).trans hS⟩
  · have x1 : p ≤ N * p := Nat.le_mul_of_pos_left _ hg.2.2.2.1
    have core_arithmetic_le_lem_5742 : 3 * N₀ ^ 2 * (N₀ * N * N₀) * p ≤ N * p * (N * p) := by
      rw [show 3 * N₀ ^ 2 * (N₀ * N * N₀) * p = 3 * N₀ ^ 4 * (N * p) by ring]; exact Nat.mul_le_mul_right _ (by omega)
    have core_arithmetic_le_lem_5916 : 2 * p ^ combinatoricsGraphDef_290 + 1 ≤ N * p * (N * p) ^ combinatoricsGraphDef_290 := (show _ ≤ 3 * p ^ combinatoricsGraphDef_290 by have := pow_pos hp.out.pos combinatoricsGraphDef_290; omega).trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left x1 _))
    refine l.not_ge (this.trans ((Nat.mul_le_mul (Nat.mul_le_mul (show _ ≤ N * p by omega) (Nat.pow_le_pow_left core_arithmetic_le_lem_5742 _)) core_arithmetic_le_lem_5916).trans ?_))
    generalize N * p = X at *
    exact (show _ = X ^ (2 * combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + 2) by ring).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨B, m, l⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun i m => f1 i (matrixLinearDef_1370 m)) l
  obtain ⟨B, rfl⟩ := CoreArithmeticNs3878.tensor_liouville_prop_lem_2 (n0 B m)
  have h_le_hyp_2858 := core_arithmetic_eq_lem_8622 (p := p) (n0 _ m)
  have k := fun i (m : i ∈ s'.filter (f · = B.1)) => a2 i (matrixLinearDef_1370 (Finset.mem_filter.1 m).1) B (Finset.mem_filter.1 m).2.symm
  have coreArithmeticDef_1746 := fun i (m : i ∈ s'.filter (f · = B.1)) => ht i (matrixLinearDef_1370 (Finset.mem_filter.1 m).1)
  have key : ∀ i ∈ s'.filter (f · = B.1), ∀ x M, Commute x (t i) → LinearRecurrenceNs14 M (g⁻¹ * x * g) → CoreArithmeticNs2324 (N₀ * M * N₀) ((A i).1⁻¹ * x.1 * (A i).1) :=
    fun i m x M c d => coe_units_inv (A i) ▸ ((h_le_hyp_2858.mul (((k i m).core_arithmetic_eq_lem_90.mul d).mul (k i m))).mul h_le_hyp_2858.core_arithmetic_eq_lem_90).convexMeasureDef_16 (core_arithmetic_eq_lem_24858 c _ _ _)
  obtain ⟨i, polynomial_rings_eq_lem, j, matrix_linear_mem_of_norm_lem_8, ne, κ, h_eq_hyp_7416, h⟩ := sum_le_of_card_lem_18 p e eg (by omega) _ _ γ θ ι _ (fun _ => P) (fun i => (A i).1)
    ⟨mul_pos three_pos (pow_pos h_le_hyp_2858.1 2), dvd_mul_right _ _, (Nat.coprime_of_lt_prime (mul_pos three_pos (pow_pos h_le_hyp_2858.1 2)).ne' (by omega) hp.out).symm⟩
    l mvpolyPolyDef_720.1 fun i m => ⟨(rat p e eg (by omega) P b γ bs).1, mvpolyPolyDef_720.2.1, a1 i (matrixLinearDef_1370 (Finset.mem_filter.1 m).1), fun n =>
      key i m (γ ^ n) 1 (((hT _ (coreArithmeticDef_1746 i m)).2.2 _ (.inr h_step_hyp_17528)).pow_left n) ((h_step_hyp_51718.pow n).convexMeasureDef_16 (computable_eq_lem _ _ _)),
      key i m θ N ((hT _ (coreArithmeticDef_1746 i m)).2.2 _ (.inl rfl)) hg.2.2.2⟩
  obtain ⟨⟨κ, rfl⟩, h_step_hyp_20058, -⟩ := (gp _ (.inr ⟨_, rfl⟩)).2 κ h_eq_hyp_7416
  simp only [← coe_units_inv, ← Units.val_mul, Units.val_inj] at h h_step_hyp_20058
  have c : ∀ x : U D.n p, x.1 ∈ matrix_linear_exists_lem_1216 D p (3 * N₀ ^ 2) → ∀ q, CoreArithmeticNs816 q 1 ((artin_galois_le_lem_2710 p B)⁻¹ * x * artin_galois_le_lem_2710 p B).1 := fun x m =>
    norm_eq_lem_24 h_le_hyp_2858 (norm_le_lem_270.2 fun q => (norm_le_lem_270.1 m.2.1 q).mono (ideal_dvd_lem_2 q (dvd_mul_left _ _)))
  have d : LinearRecurrenceNs14 1 (g⁻¹ * ((t i)⁻¹ * (A i * κ * (A j)⁻¹) * t j) * g) := (((k i polynomial_rings_eq_lem).mul (core_arithmetic_iff_lem_510.2 fun q => ⟨c κ h_eq_hyp_7416 q,
    (by group : (artin_galois_le_lem_2710 p B)⁻¹ * κ⁻¹ * artin_galois_le_lem_2710 p B = ((artin_galois_le_lem_2710 p B)⁻¹ * κ * artin_galois_le_lem_2710 p B)⁻¹) ▸ c _ h_step_hyp_20058 q⟩)).mul (k j matrix_linear_mem_of_norm_lem_8).core_arithmetic_eq_lem_90).convexMeasureDef_16 (by group)
  have z : PolynomialRingsNs988 e γ θ _ := ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨i, (Finset.mem_filter.1 polynomial_rings_eq_lem).1, j, (Finset.mem_filter.1 matrix_linear_mem_of_norm_lem_8).1, ne, _, ⟨z, (r2 _ _ h.2.2.2).1, _,
    T.mul_mem (T.inv_mem (coreArithmeticDef_1746 i polynomial_rings_eq_lem)) (coreArithmeticDef_1746 j matrix_linear_mem_of_norm_lem_8), d.convexMeasureDef_16 (by rw [mul_assoc (t i)⁻¹, ((hT _ (coreArithmeticDef_1746 j matrix_linear_mem_of_norm_lem_8)).2.2 _ (.inr z)).eq, mul_assoc (t i)⁻¹])⟩, d⟩

omit hp
variable {n : ℕ} {x y : U n p} {q : primeDef_186 p}
def ev (q : primeDef_186 p) : U n p →* (CoreArithmeticNs1920 n ℚ_[q.1.1])ˣ := core_arithmetic_le_lem_90 (Pi.evalRingHom (fun q : primeDef_186 p => ℚ_[q.1.1]) q)
theorem core_arithmetic_eq_lem_24982 (h : ev q x = ev q y) (i j) : x.1 i j q = y.1 i j q := congrArg (·.1 i j) h
theorem matrix_norm_eq_lem_12 {N : ℕ} (h : ev q x = ev q y) (c : CoreArithmeticNs816 q 1 ((N : PolynomialRingsNs402 p) • x.1)) : CoreArithmeticNs816 q 1 ((N : PolynomialRingsNs402 p) • y.1) := fun i j =>
  (congrArg (‖(N : ℚ_[q.1.1]) * ·‖) (core_arithmetic_eq_lem_24982 h i j)).symm.trans_le (c i j)
theorem matrix_eq_lem_776 {κ κ' : Type} {a b : Matrix κ κ' (PolynomialRingsNs402 p)} (h : ∀ q, a.map (Pi.evalRingHom (fun q : primeDef_186 p => ℚ_[q.1.1]) q) =
    b.map (Pi.evalRingHom (fun q : primeDef_186 p => ℚ_[q.1.1]) q)) : a = b := Matrix.ext fun i j => funext fun q => congrFun₂ (h q) i j
theorem core_arithmetic_exists_of_log_surj_lem (f : ∀ q : primeDef_186 p, (CoreArithmeticNs1920 n ℚ_[q.1.1])ˣ) : ∃ t : U n p, ∀ q, ev q t = f q :=
  have : (of fun i j q => (f q).1 i j : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)) * (of fun i j q => (f q)⁻¹.1 i j : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)) = 1 := matrix_eq_lem_776 fun q =>
    Matrix.map_mul.trans ((f q).mul_inv.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, fun _ => Units.ext rfl⟩
theorem artin_galois_iff_of_mvpoly_poly_lem_14 {Λ : MatrixMatrixSumStruct n} (h : ∀ q, MatrixLinearNs2814 Λ (ev q x).1) : MatrixLinearNs2814 Λ x.1 := R.matrix_iff_lem_24.2 (matrix_eq_lem_776 fun q => by
  rw [Matrix.map_mul, Matrix.map_mul]; exact R.matrix_iff_lem_24.1 (h q))
theorem core_arithmetic_eq_lem_12336 {N F : ℕ} {s : CoreArithmeticNs1920 n ℚ} (a : ¬ q.1.1 ∣ F) (h : ∃ A, matrixMatrixDef_106 A = (N : ℚ) • (F : ℚ) • s) : CoreArithmeticNs816 q 1 ((N : PolynomialRingsNs402 p) • matrix_linear_prop_lem_860 p s) := by
  have := core_arithmetic_eq_lem_7400 (q := q) h
  rwa [matrix_iff_lem_102, smul_comm, ← mul_one (1 : ℝ), ← congrArg (· * 1) (Padic.norm_natCast_eq_one_iff.2 ((q.1.2.coprime_iff_not_dvd).2 a)),
    schemes_curves_iff_lem_200 (Nat.pos_of_ne_zero fun e : F = 0 => a (e ▸ dvd_zero _))] at this
include hp
variable {e} {P : ArtinGaloisNs1088 e} {γ θ g w : U D.n p} {c N N₁ : ℕ} (h : ArtinGaloisNs2926 e c) (hw : MatrixLinearNs2814 D.L w.1) (abs_lt_lem_58 : LinearRecurrenceNs14 1 w)
include h hw abs_lt_lem_58
theorem core_arithmetic_dvd_of_card_lem (d : ArtinGaloisNs2300 e P γ θ g N N₁) (𝒪 : Submonoid (CoreArithmeticNs1920 D.n ℚ)) (b : ∀ o ∈ 𝒪, ∃ A, matrixMatrixDef_106 A = (N₁ : ℚ) • o) {ι : Type} (s : Finset ι)
    (x : ι → (CoreArithmeticNs1920 D.n ℚ)ˣ) (F : ι → ℕ) (hx : ∀ i ∈ s, MatrixLinearNs2814 D.L (x i).1 ∧ (∀ η, η = θ ∨ PolynomialRingsNs988 e γ θ η → Commute (w⁻¹ * η * w) (artin_galois_le_lem_2710 p (x i))) ∧
      (F i : ℚ) • (x i).1 ∈ 𝒪 ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ 𝒪) (l : (N * p) ^ c < s.card) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      ∀ q : primeDef_186 p, ¬ q.1.1 ∣ F i * F j → CoreArithmeticNs816 q 1 (g⁻¹ * (w * artin_galois_le_lem_2710 p ((x i)⁻¹ * x j) * w⁻¹) * g).1 ∧
        CoreArithmeticNs816 q 1 (g⁻¹ * (w * artin_galois_le_lem_2710 p ((x j)⁻¹ * x i) * w⁻¹) * g).1 := by
  classical
  let φ := (MulAut.conj w).toMonoidHom.comp (artin_galois_le_lem_2710 p)
  let T : primeDef_186 p → Subgroup (CoreArithmeticNs1920 D.n ℚ)ˣ := fun q =>
    { carrier := {s | MatrixLinearNs2814 D.L s.1 ∧ (∀ η, η = θ ∨ PolynomialRingsNs988 e γ θ η → Commute (w⁻¹ * η * w) (artin_galois_le_lem_2710 p s)) ∧
        ∃ F : ℕ, ¬ q.1.1 ∣ F ∧ (F : ℚ) • s.1 ∈ 𝒪 ∧ (F : ℚ) • s⁻¹.1 ∈ 𝒪}
      mul_mem' := fun ⟨a, b, F, c, d⟩ ⟨a', b', F', c', d'⟩ => ⟨a.mul a', fun η m => map_mul (artin_galois_le_lem_2710 p) _ _ ▸ (b η m).mul_right (b' η m),
        F * F', q.1.2.not_dvd_mul c c', by rw [Nat.cast_mul, Units.val_mul, ← smul_mul_smul_comm]; exact mul_mem d.1 d'.1, by
          rw [_root_.mul_inv_rev, mul_comm F, Nat.cast_mul, Units.val_mul, ← smul_mul_smul_comm]; exact mul_mem d'.2 d.2⟩
      one_mem' := ⟨fun _ => by simp, fun η m => map_one (artin_galois_le_lem_2710 p) ▸ .one_right _, 1, q.1.2.not_dvd_one, by simp [one_mem]⟩
      inv_mem' := fun ⟨a, b, F, c, d⟩ => ⟨a.core_arithmetic_eq_lem_90 (Units.mul_inv _), fun η m => map_inv (artin_galois_le_lem_2710 p) _ ▸ (b η m).inv_right, F, c, d.symm⟩ }
  choose t ht using fun i => core_arithmetic_exists_of_log_surj_lem fun q : primeDef_186 p => ev q (φ (if q.1.1 ∣ F i then 1 else x i))
  have k : ∀ q, ∀ s ∈ T q, ∀ t, ev q (φ s) = ev q t → CoreArithmeticNs816 q 1 ((N₁ : PolynomialRingsNs402 p) • t.1) := fun q s ⟨_, _, F, a, o, _⟩ t e => matrix_norm_eq_lem_12 e (by
    have := ((core_arithmetic_iff_lem_510.1 abs_lt_lem_58 q).1.polynomial_rings_eq_of_matrix_lem_20 (core_arithmetic_eq_lem_12336 a (b _ o))).polynomial_rings_eq_of_matrix_lem_20 (core_arithmetic_iff_lem_510.1 abs_lt_lem_58 q).2
    rwa [mul_smul_comm, smul_mul_assoc] at this)
  obtain ⟨i, polynomial_rings_eq_lem, j, matrix_linear_mem_of_norm_lem_8, ne, r⟩ := h P γ θ g N N₁ (⨅ q, ((T q).map ((ev q).comp φ)).comap (ev q)) d (fun t m => by
    choose s m e using Subgroup.mem_iInf.1 m
    refine ⟨artin_galois_iff_of_mvpoly_poly_lem_14 fun q => e q ▸ artin_galois_eq_lem_9362 _ ((hw.mul (artin_galois_eq_lem_9362 _ (m q).1)).mul (hw.core_arithmetic_eq_lem_90 w.mul_inv)), polynomial_rings_exists_lem_14.2 ⟨d.hg.2.1.1, fun q => ⟨k q _ (m q) _ (e q),
      k q _ ((T q).inv_mem (m q)) _ (by rw [map_inv, map_inv, map_inv]; exact congrArg _ (e q))⟩⟩, fun η a => Units.ext (matrix_eq_lem_776 fun q =>
        congrArg Units.val (show ev q _ = ev q _ from ?_))⟩
    have := (((m q).2.1 η a).map (MulAut.conj w)).map (ev q)
    rw [show MulAut.conj w (w⁻¹ * η * w) = η by rw [MulAut.conj_apply]; group] at this
    rw [map_mul, map_mul, ← e q]
    exact this) ι s t (fun i m => Subgroup.mem_iInf.2 fun q => ⟨_, by
      split_ifs with a; exacts [one_mem _, ⟨(hx i m).1, (hx i m).2.1, _, a, (hx i m).2.2⟩], (ht i q).symm⟩) l
  refine ⟨i, polynomial_rings_eq_lem, j, matrix_linear_mem_of_norm_lem_8, ne, fun q a => ?_⟩
  have a1 := ht i q
  have a2 := ht j q
  rw [if_neg fun b => a (b.mul_right _)] at a1
  rw [if_neg fun b => a (b.mul_left _)] at a2
  have : ∀ i j, ev q (t i) = ev q (φ (x i)) → ev q (t j) = ev q (φ (x j)) → LinearRecurrenceNs14 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) →
      CoreArithmeticNs816 q 1 (g⁻¹ * φ ((x i)⁻¹ * x j) * g).1 := fun i j a b r u v =>
    core_arithmetic_eq_lem_24982 (show ev q (g⁻¹ * ((t i)⁻¹ * t j) * g) = ev q (g⁻¹ * φ ((x i)⁻¹ * x j) * g) by simp only [map_mul, map_inv, a, b]) u v ▸
      (core_arithmetic_iff_lem_510.1 r q).1 u v
  exact ⟨this i j a1 a2 r, this j i a2 a1 (r.core_arithmetic_eq_lem_90.convexMeasureDef_16 (by group))⟩
theorem abelian_heights_le_lem_94 {b u} {W : ℕ → matrixLinearDef_768 D.n} (bs : ComplexAnalyticNs18 P b γ.1) (mvpolyPolyDef_720 : θ.1 ∈ MatrixLinearNs806 D p ∧ PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 θ.1) ∧ Commute γ θ) (prop_fld_2294 : LinearRecurrenceNs14 N θ) (IsSubmoduleAbsExistsPred58 : MatrixLinearNs2860 u γ.1)
    (lw : ∀ M, ConvexMeasureSitesNs p M → IsNormLePred52 M (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 (W M).1)) w.1) (Q : CoreArithmeticNs1920 D.n ℚ → Prop) (hQ : ∀ s : (CoreArithmeticNs1920 D.n ℚ)ˣ, D.Hom D s.1 → Q s.1 →
      ∀ η, η = θ ∨ PolynomialRingsNs988 e γ θ η → Commute (w⁻¹ * η * w) (artin_galois_le_lem_2710 p s)) {g : CoreArithmeticNs1920 D.n ℚ} (lv : ConvexMeasureSitesNs p N₁) (hg : D.Hom D g)
    (cg : matrix_linear_prop_lem_860 p g * θ.1 = θ.1 * matrix_linear_prop_lem_860 p g) (dg : CoreArithmeticNs3878 N₁ g) (complexAnalyticDef_138 : ∃ A, matrixMatrixDef_106 (u (N₁ ^ 2)) * g = g * matrixMatrixDef_106 A) :
    Set.encard {Λ : Set (CoreArithmeticNs1920 D.n ℚ) | ∃ (s : CoreArithmeticNs1920 D.n ℚ) (d : ℕ), D.Hom D s ∧ Q s ∧ d.Coprime N₁ ∧ CoreArithmeticNs3878 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : CoreArithmeticNs1920 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = s * matrixMatrixDef_106 (W (N₁ ^ 2))⁻¹.1 * g * matrixMatrixDef_106 A}} ≤ ((N * p) ^ c : ℕ) := by
  obtain ⟨g, rfl⟩ := CoreArithmeticNs3878.tensor_liouville_prop_lem_2 dg
  obtain ⟨A, complexAnalyticDef_138⟩ := complexAnalyticDef_138
  have sqrtNormIntegralDef : ConvexMeasureSitesNs p (N₁ ^ 2) := ⟨pow_pos lv.1 2, dvd_pow lv.2.1 two_ne_zero, lv.2.2.pow_left 2⟩
  have derivSumDef_2 := core_arithmetic_eq_lem_8622 (p := p) dg
  replace lw := norm_le_lem_270.1 (lw _ sqrtNormIntegralDef)
  generalize W (N₁ ^ 2) = W at lw
  let V := core_arithmetic_le_lem_90 (Int.castRingHom ℚ) W
  have sub : ∀ x y : (CoreArithmeticNs1920 D.n ℚ)ˣ, (∀ q : primeDef_186 p, q.1.1 ∣ N₁ → CoreArithmeticNs816 q 1 ((artin_galois_le_lem_2710 p g)⁻¹ * (w * artin_galois_le_lem_2710 p (x⁻¹ * y) * w⁻¹) * artin_galois_le_lem_2710 p g).1) → ∀ B,
      (∃ (d' : ℕ) (A : CoreArithmeticNs1920 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = y.1 * V⁻¹.1 * g * matrixMatrixDef_106 A) →
      ∃ (d' : ℕ) (A : CoreArithmeticNs1920 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = x.1 * V⁻¹.1 * g * matrixMatrixDef_106 A := fun x y k B ⟨d, A, a, b⟩ => by
    obtain ⟨d', A', -, a', b'⟩ := core_arithmetic_ne_zero_lem_692 {q : primeDef_186 p | q.1.1 ∣ N₁} one_pos (α := (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)).1) fun q m => by
      have := ((norm_eq_lem_24 (x := artin_galois_le_lem_2710 p V * w⁻¹) derivSumDef_2 (norm_le_lem_270.2 fun q => ?_) q).polynomial_rings_eq_of_matrix_lem_20 (k q m)).polynomial_rings_eq_of_matrix_lem_20 (norm_eq_lem_24 (x := w * artin_galois_le_lem_2710 p V⁻¹) derivSumDef_2 (norm_le_lem_270.2 fun q => ?_) q)
      · rw [← Units.val_mul, ← Units.val_mul, show _ * _ = artin_galois_le_lem_2710 p (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)) by simp only [map_mul, map_inv]; group] at this
        rwa [Nat.cast_one, norm_one]
      · have := (lw q).mul (core_arithmetic_iff_lem_510.1 abs_lt_lem_58 q).2 (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, w.mul_inv] at this
      · have := (lw q).symm.mul (core_arithmetic_eq_lem_18032 W⁻¹.1) (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, ← matrix_eq_lem_1392, ← matrix_eq_lem_1324, W.mul_inv, K.matrix_eq_lem_350, convex_measure_eq_lem_3208] at this
    refine ⟨d' * d, A' * A, (Nat.coprime_of_dvd fun l hl c c' => a' ⟨⟨l, hl⟩, fun e => ?_⟩ c' c).mul_left a, ?_⟩
    · exact hp.out.coprime_iff_not_dvd.1 lv.2.2.symm (e ▸ c')
    rw [Nat.cast_one, one_smul] at b'
    rw [Nat.cast_mul, mul_smul, b, matrix_eq_lem_1324, ← b', smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    simp only [← Units.val_mul]
    congr 3
    group
  refine PureShimura.CoreArithmeticNs2980.IsTensorLiouvilleLtPred2 fun s hs => not_lt.1 fun l => ?_
  have : ∀ Λ ∈ s, ∃ (x : (CoreArithmeticNs1920 D.n ℚ)ˣ) (d : ℕ), D.Hom D x.1 ∧ Q x.1 ∧ d.Coprime N₁ ∧ CoreArithmeticNs3878 d x.1 ∧
      Λ = {B | ∃ (d' : ℕ) (A : CoreArithmeticNs1920 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = x.1 * V⁻¹.1 * g * matrixMatrixDef_106 A} := fun Λ m => by
    obtain ⟨x, d, k⟩ := hs m
    obtain ⟨x, rfl⟩ := CoreArithmeticNs3878.tensor_liouville_prop_lem_2 k.2.2.2.1
    exact ⟨x, d, k⟩
  choose! x F x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306 core_arithmetic_le_lem_2382 using this
  obtain ⟨i, polynomial_rings_eq_lem, j, matrix_linear_mem_of_norm_lem_8, ne, r⟩ := core_arithmetic_dvd_of_card_lem h hw abs_lt_lem_58 (g := artin_galois_le_lem_2710 p g) ⟨⟨b, bs⟩, mvpolyPolyDef_720, artin_galois_eq_lem_9362 _ hg.1, derivSumDef_2, fun q => core_arithmetic_eq_of_norm_lem_38 derivSumDef_2
    (norm_le_lem_270.1 (IsSubmoduleAbsExistsPred58 _ sqrtNormIntegralDef.1 sqrtNormIntegralDef.2.2) q).symm (core_arithmetic_eq_lem_12878 ((mul_assoc _ _ _).trans ((congrArg (_ * ·) ((matrix_eq_lem_1392 _ _).symm.trans
      ((congrArg _ complexAnalyticDef_138).trans (matrix_eq_lem_1392 _ _)))).trans ((artin_galois_le_lem_2710 p g).inv_mul_cancel_left _))) (core_arithmetic_eq_lem_18032 A)), prop_fld_2294.convexMeasureDef_16 (by rw [mul_assoc, ← show artin_galois_le_lem_2710 p g * θ = θ * artin_galois_le_lem_2710 p g from Units.ext cg, inv_mul_cancel_left])⟩
    (MonoidHom.mrange (Int.castRingHom ℚ).mapMatrix) (by rintro _ ⟨A, rfl⟩; exact ⟨_, matrix_eq_lem_2158 N₁ A⟩) s x F (fun i m =>
      let ⟨_, _, A, B, a, b⟩ := core_arithmetic_le_lem_306 i m; ⟨(x1 i m).1, hQ _ (x1 i m) (core_arithmetic_le_lem_5742 i m), ⟨A, a⟩, B, coe_units_inv (x i) ▸ b⟩) l
  replace r := fun (q : primeDef_186 p) (m : q.1.1 ∣ N₁) => r q fun k => q.1.2.not_dvd_one (((core_arithmetic_le_lem_5916 i polynomial_rings_eq_lem).mul_left (core_arithmetic_le_lem_5916 j matrix_linear_mem_of_norm_lem_8)).gcd_eq_one ▸ Nat.dvd_gcd k m)
  exact ne ((core_arithmetic_le_lem_2382 i polynomial_rings_eq_lem).trans ((Set.ext fun B => ⟨sub _ _ (fun q m => (r q m).2) B, sub _ _ (fun q m => (r q m).1) B⟩).trans (core_arithmetic_le_lem_2382 j matrix_linear_mem_of_norm_lem_8).symm))

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
