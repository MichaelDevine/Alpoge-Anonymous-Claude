import Proofs.ArtinGalois.LinearRecurrenceNs168NormIntegralEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
open Matrix PolynomialRingsNs280
open L (MatrixLinearNs2814)
open PolynomialRingsNs1684 (ConvexMeasureSitesNs matrixMatrixDef_106 CoreArithmeticNs3878)
open PureShimuraBounds.LinearRecurrenceNs168 (complexAnalyticDef_6)
section
variable {n p : ℕ}
theorem linear_recurrence_eq_lem_302 {q : primeDef_186 p} {N M : ℕ} {a : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} (d : N ∣ M) (h : CoreArithmeticNs816 q 1 ((N : PolynomialRingsNs402 p) • a)) : CoreArithmeticNs816 q 1 ((M : PolynomialRingsNs402 p) • a) := fun i j =>
  ((norm_mul (M : ℚ_[q.1.1]) _).trans_le (mul_le_mul_of_nonneg_right (ideal_dvd_lem_2 q d) (norm_nonneg _))).trans
    ((norm_mul (N : ℚ_[q.1.1]) _).symm.trans_le (h i j))
theorem schemes_curves_eq_lem_220 {G : Type} [Group G] {w η t : G} (h : Commute (w⁻¹ * η * w) t) : Commute η (w * t * w⁻¹) := by
  have := h.map (MulAut.conj w)
  rwa [show MulAut.conj w (w⁻¹ * η * w) = η by rw [MulAut.conj_apply]; group] at this
theorem linear_recurrence_exists_lem_126 {ι : Type} (t : ι → U n p) (Z : U n p → Prop) (s : Finset ι)
    (h : ∀ i ∈ s, (∃ M, ∀ k : ℕ, LinearRecurrenceNs14 M (t i ^ k)) ∧ Z (t i) ∧ ∀ η, Z η → Commute η (t i)) :
    ∃ (T : Subgroup (U n p)) (N : ℕ), (∀ i ∈ s, t i ∈ T) ∧ ∀ a ∈ T, LinearRecurrenceNs14 N a ∧ ∀ η, Z η → Commute η a := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⊥, 1, by simp, by
      rintro _ rfl
      exact ⟨core_arithmetic_iff_lem_510.2 fun _ => ⟨matrix_linear_mem_lem_1998, matrix_linear_mem_lem_1998⟩, fun _ _ => .one_right _⟩⟩
  | cons i s m ih =>
    obtain ⟨T, N, a, b⟩ := ih fun j k => h j (Finset.mem_cons_of_mem k)
    obtain ⟨⟨M, c⟩, z, d⟩ := h i (Finset.mem_cons_self _ _)
    refine ⟨⟨⟨⟨{x | ∃ a ∈ T, ∃ k : ℤ, x = a * t i ^ k}, ?_⟩, 1, one_mem _, 0, by simp⟩, ?_⟩, N * M,
      (Finset.forall_mem_cons _ _).2 ⟨⟨1, one_mem _, 1, by simp⟩, fun j k => ⟨_, a j k, 0, by simp⟩⟩, ?_⟩
    · rintro _ _ ⟨x, u, k, rfl⟩ ⟨y, v, l, rfl⟩
      exact ⟨_, mul_mem u v, k + l, by rw [_root_.zpow_add, (((b y v).2 _ z).zpow_left k).mul_mul_mul_comm]⟩
    · rintro _ ⟨x, u, k, rfl⟩
      exact ⟨_, inv_mem u, -k, by rw [← (((b x u).2 _ z).zpow_left k).eq, _root_.mul_inv_rev, _root_.zpow_neg]⟩
    · rintro _ ⟨x, u, k, rfl⟩
      refine ⟨(b x u).1.mul ?_, fun η e => ((b x u).2 η e).mul_right ((d η e).zpow_right k)⟩
      obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
      exacts [(c k).convexMeasureDef_16 (_root_.zpow_natCast _ _).symm, (c k).core_arithmetic_eq_lem_90.convexMeasureDef_16 (by rw [_root_.zpow_neg, _root_.zpow_natCast])]
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ}
theorem polynomial_rings_exists_of_coprime_lem {x : (CoreArithmeticNs1920 D.n ℚ)ˣ} {d : ℕ} (h : D.Hom D x.1) (d0 : 0 < d) (a : ∃ A, matrixMatrixDef_106 A = (d : ℚ) • x.1) (b : ∃ A, matrixMatrixDef_106 A = (d : ℚ) • x⁻¹.1) :
    CoreArithmeticNs3762.ArtinGaloisNs3002 D D d x.1 := K.complex_analytic_iff_lem_66.2 ⟨d0, coe_units_inv x ▸ x.mul_inv, h, B.core_arithmetic_eq_of_det_lem_16 h ((isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero, a,
  coe_units_inv x ▸ b⟩

theorem linear_recurrence_mem_lem_52 : PureShimuraBounds.LinearRecurrenceNs168.TensorLiouvilleNs22 := fun D C p hp e h3 c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 grp red rat sum_le_of_card_lem_18 core_arithmetic_eq_lem_1532 P γ θ g N N₁ N₂ T ⟨⟨b, bs⟩, mvpolyPolyDef_720, hg⟩ mvpolyPolyDef_250 hT ι s t ht l =>
    by_contra fun no => by
  classical
  replace no : ∀ i ∈ s, ∀ j ∈ s, LinearRecurrenceNs14 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) → i = j := fun i a j b c => by_contra fun d => no ⟨i, a, j, b, d, c⟩
  obtain ⟨gp, ga, -⟩ := grp
  obtain ⟨g1, gi⟩ := gp _ (.inl (.inr rfl))
  have r2 := fun P Q => (red.2.1 P Q).2
  have h_step_hyp_51718 := core_arithmetic_eq_of_prime_lem_114 hp.out hg.2.1 (core_arithmetic_eq_lem_12590 bs.2.2.2.1) hg.2.2.1
  have h_step_hyp_17528 : PolynomialRingsNs988 e γ θ γ := ⟨matrix_mem_lem_252 bs.2.2.2.1, .refl _, mvpolyPolyDef_720.2.2⟩
  let S : Submonoid (U D.n p) :=
    { carrier := {η | PolynomialRingsNs988 e γ θ η ∧ PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 η.1) ∧ ∃ t ∈ T, LinearRecurrenceNs14 1 (g⁻¹ * (t * η) * g)}
      mul_mem' := fun ⟨a, b, t, c, d⟩ ⟨a', b', t', c', d'⟩ => ⟨⟨(gi _ a.1).2.2 _ a'.1, a.2.1.mul_left a'.2.1, a.2.2.mul_left a'.2.2⟩,
        (r2 _ _ b').2.1 _ (.inl (core_arithmetic_eq_lem_19172 (P := P) _ _ ▸ (r2 _ _ b).2.2 _ (ga a'.1))), _, T.mul_mem c c',
        (d.mul d').convexMeasureDef_16 (core_arithmetic_eq_lem_3506 ((hT _ c').2 _ (.inr a)) _ _ _)⟩
      one_mem' := ⟨⟨g1, .one_left _, .one_left _⟩, (core_arithmetic_eq_lem_14808 (P := P)).symm ▸ (r2 _ _ mvpolyPolyDef_720.2.1).2.1 _ (.inl (r2 _ _ mvpolyPolyDef_720.2.1).1), 1, T.one_mem,
        (h_step_hyp_51718.pow 0).convexMeasureDef_16 (by group)⟩ }
  have hS := core_arithmetic_eq_lem_1532 P b γ (S.map (Units.coeHom _)) (N₂ * (N₁ * 1 * N₁)) bs (by
    rintro _ ⟨η, ⟨a, b, t, c, d⟩, rfl⟩
    exact ⟨a.1, b, congrArg Units.val a.2.1, ((hT t c).1.core_arithmetic_eq_lem_90.mul ((hg.2.1.mul d).mul hg.2.1.core_arithmetic_eq_lem_90)).convexMeasureDef_16 (y := η) (by group)⟩)
  rw [Submonoid.coe_map, Units.coeHom_injective.encard_image, ← Nat.cast_pow] at hS
  have := PureShimura.CoreArithmeticNs2980.mvpoly_poly_val_le_lem s (fun i j => ∃ η ∈ S, LinearRecurrenceNs14 1 (g⁻¹ * ((t i)⁻¹ * η * t j) * g)) (B := (3 * N * p) ^ combinatoricsGraphDef_634) (fun s' matrixLinearDef_1370 l => ?_) fun j _ =>
    ⟨(inj_eq_lem_188 _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.mul d.core_arithmetic_eq_lem_90).convexMeasureDef_16 (by group))).trans hS,
      (inj_eq_lem_188 _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.core_arithmetic_eq_lem_90.mul d).convexMeasureDef_16 (by group))).trans hS⟩
  · have x1 : p ≤ N * p := Nat.le_mul_of_pos_left _ hg.2.2.2.1
    have core_arithmetic_le_lem_5742 : 3 * N * p ≤ N * p * (N * p) := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have core_arithmetic_le_lem_5916 : 2 * p ^ combinatoricsGraphDef_290 + 1 ≤ N * p * (N * p) ^ combinatoricsGraphDef_290 := (show _ ≤ 3 * p ^ combinatoricsGraphDef_290 by have := pow_pos hp.out.pos combinatoricsGraphDef_290; omega).trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left x1 _))
    exact l.not_ge (this.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left core_arithmetic_le_lem_5742 _) core_arithmetic_le_lem_5916).trans_eq (by generalize N * p = X; ring)))
  have coreArithmeticDef_1746 := fun i (m : i ∈ s') => (ht i (matrixLinearDef_1370 m)).1
  have key : ∀ i x M, Commute x (t i) → LinearRecurrenceNs14 M (g⁻¹ * x * g) → CoreArithmeticNs2324 M ((t i * g).1⁻¹ * x.1 * (t i * g).1) :=
    fun i x M c d => coe_units_inv (t i * g) ▸ d.convexMeasureDef_16 (y := (t i * g)⁻¹ * x * (t i * g)) (by
      conv_lhs => rw [← c.symm.inv_mul_cancel]
      group) rfl
  obtain ⟨i, polynomial_rings_eq_lem, j, matrix_linear_mem_of_norm_lem_8, ne, κ, h_eq_hyp_7416, h⟩ := sum_le_of_card_lem_18 _ _ γ θ ι _ (fun _ => P) (fun i => (t i * g).1) ⟨three_pos, dvd_rfl, K.matrix_linear_eq_lem_12938 h3⟩
    l mvpolyPolyDef_720.1 fun i m => ⟨(rat P b γ bs).1, mvpolyPolyDef_720.2.1, K.core_arithmetic_mem_lem_1212 (ht i (matrixLinearDef_1370 m)).2 mvpolyPolyDef_250, key i γ 1 ((hT _ (coreArithmeticDef_1746 i m)).2 _ (.inr h_step_hyp_17528)) h_step_hyp_51718,
      key i θ N ((hT _ (coreArithmeticDef_1746 i m)).2 _ (.inl rfl)) hg.2.2.2⟩
  obtain ⟨⟨κ, rfl⟩, -⟩ := (gp _ (.inr ⟨_, rfl⟩)).2 κ h_eq_hyp_7416
  simp only [← coe_units_inv, ← Units.val_mul, Units.val_inj] at h
  have d : LinearRecurrenceNs14 1 (g⁻¹ * ((t i)⁻¹ * (t i * g * κ * (t j * g)⁻¹) * t j) * g) := (core_arithmetic_eq_lem_12590 h_eq_hyp_7416).convexMeasureDef_16 (by group)
  have z : PolynomialRingsNs988 e γ θ _ := ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨i, polynomial_rings_eq_lem, j, matrix_linear_mem_of_norm_lem_8, ne, _, ⟨z, (r2 _ _ h.2.2.2).1, _, T.mul_mem (T.inv_mem (coreArithmeticDef_1746 i polynomial_rings_eq_lem)) (coreArithmeticDef_1746 j matrix_linear_mem_of_norm_lem_8),
    d.convexMeasureDef_16 (by rw [mul_assoc (t i)⁻¹, ((hT _ (coreArithmeticDef_1746 j matrix_linear_mem_of_norm_lem_8)).2 _ (.inr z)).eq, mul_assoc (t i)⁻¹])⟩, d⟩

section
variable [hp : Fact p.Prime] (matrix_linear_eq_lem_1756 : E.IsMatrixLinearExistsPred252) (core_arithmetic_le_lem_4224 : E.ArtinGaloisNs452 D) (h3 : 3 < p)
include matrix_linear_eq_lem_1756 core_arithmetic_le_lem_4224 h3
theorem artin_galois_eq_lem_6632 {x : (CoreArithmeticNs1920 D.n ℚ)ˣ} {F N₁ : ℕ} (hx : D.Hom D x.1) (sp : (minpoly ℚ x.1).Separable) (artinGaloisDef_144 : 0 < F) (n0 : 0 < N₁)
    {𝒪 : Submonoid (CoreArithmeticNs1920 D.n ℚ)} (b : ∀ o ∈ 𝒪, ∃ A, matrixMatrixDef_106 A = (N₁ : ℚ) • o) (o : (F : ℚ) • x.1 ∈ 𝒪 ∧ (F : ℚ) • x⁻¹.1 ∈ 𝒪) :
    ∃ t : U D.n p, t.1 ∈ MatrixLinearNs806 D p ∧ (∀ q : primeDef_186 p, ¬ q.1.1 ∣ F → ev q t = ev q (artin_galois_le_lem_2710 p (x ^ complexAnalyticDef_6 D.n))) ∧
      (∀ η, Commute η (artin_galois_le_lem_2710 p x) → Commute η t) ∧ ∃ M, ∀ k : ℕ, LinearRecurrenceNs14 M (t ^ k) := by
  classical
  choose τ t1 t2 j matrix_linear_le_lem_2088 using fun q : primeDef_186 p => PureShimuraBounds.LinearRecurrenceNs168.artin_galois_eq_lem_2698 _ D.L q.1.1 (ev q (artin_galois_le_lem_2710 p x)) (L.det_ne_zero_lem_14 D.mem) (artin_galois_eq_lem_9362 _ (artin_galois_eq_lem_9362 _ hx.1))
    ⟨_, sp.map (f := algebraMap ℚ _), by
      rw [Polynomial.aeval_map_algebraMap]
      exact (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℚ_[q.1.1]).mapMatrix x.1 _).trans (by rw [minpoly.aeval, map_zero])⟩
  have ind : ∀ S : Finset (primeDef_186 p), ∃ σ : U D.n p, σ.1 ∈ MatrixLinearNs806 D p ∧ ∀ q, ev q σ = if q ∈ S then τ q else 1 := fun S => by
    induction S using Finset.cons_induction with
    | empty => exact ⟨1, K.core_arithmetic_mem_lem_922 K.matrix_linear_exists_lem_464, by simp⟩
    | cons q S m ih =>
      obtain ⟨σ, a, c⟩ := ih
      obtain ⟨ρ, r1, r2⟩ := B.core_arithmetic_exists_lem_474 h3 matrix_linear_eq_lem_1756 core_arithmetic_le_lem_4224 (t1 q)
      obtain ⟨ρ, rfl⟩ := (B.core_arithmetic_eq_lem_15986 h3 r1).1
      refine ⟨σ * ρ, K.core_arithmetic_mem_lem_1212 a r1, fun q' => ?_⟩
      rw [map_mul, c]
      obtain rfl | ne := eq_or_ne q' q
      · rw [if_neg m, if_pos (Finset.mem_cons_self _ _), one_mul]; exact Units.ext r2.1
      · rw [show ev q' ρ = 1 from Units.ext (r2.2 q' ne), mul_one]; simp [ne]
  obtain ⟨S, hS⟩ : ∃ S : Finset (primeDef_186 p), ∀ q, q ∈ S ↔ q.1.1 ∣ F := ⟨F.divisors.preimage (·.1.1) fun _ _ _ _ e => Subtype.ext (Subtype.ext e),
    fun q => Finset.mem_preimage.trans (Nat.mem_divisors.trans (and_iff_left artinGaloisDef_144.ne'))⟩
  obtain ⟨σ, a, c⟩ := ind S
  have e1 : ∀ q : primeDef_186 p, ¬ q.1.1 ∣ F → ev q (artin_galois_le_lem_2710 p x ^ complexAnalyticDef_6 D.n * σ) = ev q (artin_galois_le_lem_2710 p (x ^ complexAnalyticDef_6 D.n)) := fun q m => by
    rw [map_mul, c, if_neg (mt (hS q).1 m), mul_one, map_pow (artin_galois_le_lem_2710 p)]
  refine ⟨artin_galois_le_lem_2710 p x ^ complexAnalyticDef_6 D.n * σ, K.core_arithmetic_mem_lem_1212 (B.abs_exists_lem_514 (K.prime_mem_lem_40 (polynomial_rings_exists_of_coprime_lem hx (mul_pos n0 artinGaloisDef_144) (by rw [Nat.cast_mul, mul_smul]; exact b _ o.1)
    (by rw [Nat.cast_mul, mul_smul]; exact b _ o.2))) _) a, e1, fun η k => (k.pow_right _).mul_right (Units.ext (matrix_eq_lem_776 fun q =>
      congrArg Units.val (show ev q _ = ev q _ from ?_))), N₁ * ∏ q ∈ S, q.1.1 ^ j q, fun k => polynomial_rings_exists_lem_14.2 ⟨mul_pos n0 (Finset.prod_pos fun q _ =>
        pow_pos q.1.2.pos _), fun q => ?_⟩⟩
  · rw [map_mul, map_mul, c]
    split_ifs
    exacts [t2 q _ (k.map (ev q)), Commute.one_right _]
  by_cases m : q.1.1 ∣ F
  · have e2 : ev q ((artin_galois_le_lem_2710 p x ^ complexAnalyticDef_6 D.n * σ) ^ k) = (ev q (artin_galois_le_lem_2710 p x) ^ complexAnalyticDef_6 D.n * τ q) ^ k := by
      rw [map_pow, map_mul, c, if_pos ((hS q).2 m), map_pow]
    have : ∀ y : U D.n p, (∀ u v, ‖(ev q y).1 u v‖ ≤ q.1.1 ^ j q) → CoreArithmeticNs816 q 1 (((N₁ * ∏ q ∈ S, q.1.1 ^ j q : ℕ) : PolynomialRingsNs402 p) • y.1) := fun y r =>
      linear_recurrence_eq_lem_302 ((Finset.dvd_prod_of_mem (fun q : primeDef_186 p => q.1.1 ^ j q) ((hS q).2 m)).mul_left _) fun u v =>
        ((norm_mul ((q.1.1 ^ j q : ℕ) : ℚ_[q.1.1]) _).trans_le (mul_le_mul_of_nonneg_left (r u v) (norm_nonneg _))).trans_eq (by
          rw [Nat.cast_pow, norm_pow, Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 q.1.2.ne_zero), one_pow])
    exact ⟨this _ fun u v => e2 ▸ (matrix_linear_le_lem_2088 q k u v).1, this _ fun u v => by rw [map_inv, e2]; exact (matrix_linear_le_lem_2088 q k u v).2⟩
  have : ∀ (y : (CoreArithmeticNs1920 D.n ℚ)ˣ) t, (F : ℚ) • y.1 ∈ 𝒪 → ev q (artin_galois_le_lem_2710 p (y ^ (complexAnalyticDef_6 D.n * k))) = ev q t →
      CoreArithmeticNs816 q 1 (((N₁ * ∏ q ∈ S, q.1.1 ^ j q : ℕ) : PolynomialRingsNs402 p) • t.1) := fun y t r e => linear_recurrence_eq_lem_302 (dvd_mul_right _ _) (matrix_norm_eq_lem_12 e
    (core_arithmetic_eq_lem_12336 (F := F ^ (complexAnalyticDef_6 D.n * k)) (fun d => m (q.1.2.dvd_of_dvd_pow d)) (b _ (by
      rw [Nat.cast_pow, Units.val_pow_eq_pow_val, ← smul_pow]; exact pow_mem r _))))
  have e2 : ev q (artin_galois_le_lem_2710 p (x ^ (complexAnalyticDef_6 D.n * k))) = ev q ((artin_galois_le_lem_2710 p x ^ complexAnalyticDef_6 D.n * σ) ^ k) := by rw [map_pow _ _ k, e1 q m, pow_mul, map_pow _ _ k, map_pow _ _ k]
  exact ⟨this x _ o.1 e2, this x⁻¹ _ o.2 (by rw [inv_pow, map_inv, map_inv, map_inv, e2])⟩

variable {e : ConvexMeasureNs1330 D C p} {P : ArtinGaloisNs1088 e} {γ θ g w : U D.n p} {c N N₁ : ℕ} (h : PureShimuraBounds.LinearRecurrenceNs168.ArtinGaloisNs2926 e c) (hw : w.1 ∈ MatrixLinearNs806 D p) (abs_lt_lem_58 : LinearRecurrenceNs14 1 w)
include h hw abs_lt_lem_58
theorem linear_recurrence_dvd_of_separable_card_lem (d : ArtinGaloisNs2300 e P γ θ g N N₁) (mvpolyPolyDef_250 : g.1 ∈ MatrixLinearNs806 D p) (𝒪 : Submonoid (CoreArithmeticNs1920 D.n ℚ)) (b : ∀ o ∈ 𝒪, ∃ A, matrixMatrixDef_106 A = (N₁ : ℚ) • o) {ι : Type}
    (s : Finset ι) (x : ι → (CoreArithmeticNs1920 D.n ℚ)ˣ) (F : ι → ℕ) (hx : ∀ i ∈ s, (D.Hom D (x i).1 ∧ (minpoly ℚ (x i).1).Separable ∧ 0 < F i ∧
      ∀ j ∈ s, Commute (artin_galois_le_lem_2710 p (x j)) (artin_galois_le_lem_2710 p (x i))) ∧ (∀ η, η = θ ∨ PolynomialRingsNs988 e γ θ η → Commute (w⁻¹ * η * w) (artin_galois_le_lem_2710 p (x i))) ∧
      (F i : ℚ) • (x i).1 ∈ 𝒪 ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ 𝒪) (l : (N * p) ^ c < s.card) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      ∀ q : primeDef_186 p, ¬ q.1.1 ∣ F i * F j → CoreArithmeticNs816 q 1 (g⁻¹ * (w * artin_galois_le_lem_2710 p ((x i ^ complexAnalyticDef_6 D.n)⁻¹ * x j ^ complexAnalyticDef_6 D.n) * w⁻¹) * g).1 ∧
        CoreArithmeticNs816 q 1 (g⁻¹ * (w * artin_galois_le_lem_2710 p ((x j ^ complexAnalyticDef_6 D.n)⁻¹ * x i ^ complexAnalyticDef_6 D.n) * w⁻¹) * g).1 := by
  choose! t t1 t2 matrix_linear_le_lem_2088 M matrix_linear_lt_lem_352 using fun i m => artin_galois_eq_lem_6632 matrix_linear_eq_lem_1756 core_arithmetic_le_lem_4224 h3 (hx i m).1.1 (hx i m).1.2.1 (hx i m).1.2.2.1 d.hg.2.1.1 b (hx i m).2.2
  obtain ⟨T, N₂, T1, MatrixLinearNs352⟩ := linear_recurrence_exists_lem_126 (fun i => w * t i * w⁻¹) (fun η => (η = θ ∨ PolynomialRingsNs988 e γ θ η) ∨ ∃ j ∈ s, η = w * t j * w⁻¹) s fun i m =>
    ⟨⟨M i, fun k => ((abs_lt_lem_58.mul (matrix_linear_lt_lem_352 i m k)).mul abs_lt_lem_58.core_arithmetic_eq_lem_90).convexMeasureDef_16 conj_pow.symm⟩, .inr ⟨i, m, rfl⟩, fun η a => schemes_curves_eq_lem_220 (matrix_linear_le_lem_2088 i m _ (a.elim
      ((hx i m).2.1 η) fun ⟨j, m', a⟩ => by
        rw [a, show w⁻¹ * (w * t j * w⁻¹) * w = t j by group]
        exact (matrix_linear_le_lem_2088 j m' _ ((hx j m').1.2.2.2 i m)).symm))⟩
  obtain ⟨i, polynomial_rings_eq_lem, j, matrix_linear_mem_of_norm_lem_8, ne, r⟩ := h P γ θ g N N₁ N₂ T d mvpolyPolyDef_250 (fun t m => ⟨(MatrixLinearNs352 t m).1, fun η a => (MatrixLinearNs352 t m).2 η (.inl a)⟩) ι s _
    (fun i m => ⟨T1 i m, K.core_arithmetic_mem_lem_1212 (K.core_arithmetic_mem_lem_1212 hw (t1 i m)) (coe_units_inv w ▸ (K.core_arithmetic_mem_lem_938 h3 hw).2)⟩) l
  refine ⟨i, polynomial_rings_eq_lem, j, matrix_linear_mem_of_norm_lem_8, ne, fun q a => ?_⟩
  have a1 := t2 i polynomial_rings_eq_lem q fun b => a (b.mul_right _)
  have a2 := t2 j matrix_linear_mem_of_norm_lem_8 q fun b => a (b.mul_left _)
  have : ∀ i j, ev q (t i) = ev q (artin_galois_le_lem_2710 p (x i ^ complexAnalyticDef_6 D.n)) → ev q (t j) = ev q (artin_galois_le_lem_2710 p (x j ^ complexAnalyticDef_6 D.n)) →
      LinearRecurrenceNs14 1 (g⁻¹ * (w * ((t i)⁻¹ * t j) * w⁻¹) * g) → CoreArithmeticNs816 q 1 (g⁻¹ * (w * artin_galois_le_lem_2710 p ((x i ^ complexAnalyticDef_6 D.n)⁻¹ * x j ^ complexAnalyticDef_6 D.n) * w⁻¹) * g).1 :=
    fun i j a b r u v => core_arithmetic_eq_lem_24982 (show ev q (g⁻¹ * (w * ((t i)⁻¹ * t j) * w⁻¹) * g) =
      ev q (g⁻¹ * (w * artin_galois_le_lem_2710 p ((x i ^ complexAnalyticDef_6 D.n)⁻¹ * x j ^ complexAnalyticDef_6 D.n) * w⁻¹) * g) by simp only [map_mul, map_inv, a, b]) u v ▸ (core_arithmetic_iff_lem_510.1 r q).1 u v
  exact ⟨this i j a1 a2 (r.convexMeasureDef_16 (by group)), this j i a2 a1 (r.core_arithmetic_eq_lem_90.convexMeasureDef_16 (by group))⟩
theorem linear_recurrence_prop_of_separable_lem_2 {b u} {W : ℕ → matrixLinearDef_768 D.n} (bs : ComplexAnalyticNs18 P b γ.1) (mvpolyPolyDef_720 : θ.1 ∈ MatrixLinearNs806 D p ∧ PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 θ.1) ∧ Commute γ θ) (prop_fld_2294 : LinearRecurrenceNs14 N θ) (IsSubmoduleAbsExistsPred58 : MatrixLinearNs2860 u γ.1)
    (lw : ∀ M, ConvexMeasureSitesNs p M → IsNormLePred52 M (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 (W M).1)) w.1) (Q : CoreArithmeticNs1920 D.n ℚ → Prop) (hQ : ∀ s : (CoreArithmeticNs1920 D.n ℚ)ˣ, D.Hom D s.1 → Q s.1 →
      ((minpoly ℚ s.1).Separable ∧ ∀ s' : (CoreArithmeticNs1920 D.n ℚ)ˣ, D.Hom D s'.1 → Q s'.1 → Commute (artin_galois_le_lem_2710 p s') (artin_galois_le_lem_2710 p s)) ∧ ∀ η, η = θ ∨ PolynomialRingsNs988 e γ θ η → Commute (w⁻¹ * η * w) (artin_galois_le_lem_2710 p s)) {g : CoreArithmeticNs1920 D.n ℚ} (lv : ConvexMeasureSitesNs p N₁) (hg : D.Hom D g)
    (cg : matrix_linear_prop_lem_860 p g * θ.1 = θ.1 * matrix_linear_prop_lem_860 p g) (dg : CoreArithmeticNs3878 N₁ g) (complexAnalyticDef_138 : ∃ A, matrixMatrixDef_106 (u (N₁ ^ 2)) * g = g * matrixMatrixDef_106 A) :
    Set.encard {Λ : Set (CoreArithmeticNs1920 D.n ℚ) | ∃ (s : CoreArithmeticNs1920 D.n ℚ) (d : ℕ), D.Hom D s ∧ Q s ∧ d.Coprime N₁ ∧ CoreArithmeticNs3878 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : CoreArithmeticNs1920 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = s ^ complexAnalyticDef_6 D.n * matrixMatrixDef_106 (W (N₁ ^ 2))⁻¹.1 * g * matrixMatrixDef_106 A}} ≤ ((N * p) ^ c : ℕ) := by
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
      Λ = {B | ∃ (d' : ℕ) (A : CoreArithmeticNs1920 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = (x ^ complexAnalyticDef_6 D.n).1 * V⁻¹.1 * g * matrixMatrixDef_106 A} := fun Λ m => by
    obtain ⟨x, d, k⟩ := hs m
    obtain ⟨x, rfl⟩ := CoreArithmeticNs3878.tensor_liouville_prop_lem_2 k.2.2.2.1
    exact ⟨x, d, k⟩
  choose! x F x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306 core_arithmetic_le_lem_2382 using this
  obtain ⟨i, polynomial_rings_eq_lem, j, matrix_linear_mem_of_norm_lem_8, ne, r⟩ := linear_recurrence_dvd_of_separable_card_lem matrix_linear_eq_lem_1756 core_arithmetic_le_lem_4224 h3 h hw abs_lt_lem_58 (g := artin_galois_le_lem_2710 p g) ⟨⟨b, bs⟩, mvpolyPolyDef_720, artin_galois_eq_lem_9362 _ hg.1, derivSumDef_2, fun q => core_arithmetic_eq_of_norm_lem_38 derivSumDef_2
    (norm_le_lem_270.1 (IsSubmoduleAbsExistsPred58 _ sqrtNormIntegralDef.1 sqrtNormIntegralDef.2.2) q).symm (core_arithmetic_eq_lem_12878 ((mul_assoc _ _ _).trans ((congrArg (_ * ·) ((matrix_eq_lem_1392 _ _).symm.trans
      ((congrArg _ complexAnalyticDef_138).trans (matrix_eq_lem_1392 _ _)))).trans ((artin_galois_le_lem_2710 p g).inv_mul_cancel_left _))) (core_arithmetic_eq_lem_18032 A)), prop_fld_2294.convexMeasureDef_16 (by rw [mul_assoc, ← show artin_galois_le_lem_2710 p g * θ = θ * artin_galois_le_lem_2710 p g from Units.ext cg, inv_mul_cancel_left])⟩
    (K.prime_mem_lem_40 (polynomial_rings_exists_of_coprime_lem hg dg.1 (dg.2.2.imp fun _ a => a.elim fun _ => And.left) (coe_units_inv g ▸ dg.2.2.elim fun _ a => a.imp fun _ => And.right))) (MonoidHom.mrange (Int.castRingHom ℚ).mapMatrix) (by rintro _ ⟨A, rfl⟩; exact ⟨_, matrix_eq_lem_2158 N₁ A⟩) s x F (fun i m =>
      let ⟨linear_recurrence_eq_lem_96, _, A, B, a, b⟩ := core_arithmetic_le_lem_306 i m; let k := hQ _ (x1 i m) (core_arithmetic_le_lem_5742 i m)
      ⟨⟨x1 i m, k.1.1, linear_recurrence_eq_lem_96, fun j m' => k.1.2 _ (x1 j m') (core_arithmetic_le_lem_5742 j m')⟩, k.2, ⟨A, a⟩, B, coe_units_inv (x i) ▸ b⟩) l
  replace r := fun (q : primeDef_186 p) (m : q.1.1 ∣ N₁) => r q fun k => q.1.2.not_dvd_one (((core_arithmetic_le_lem_5916 i polynomial_rings_eq_lem).mul_left (core_arithmetic_le_lem_5916 j matrix_linear_mem_of_norm_lem_8)).gcd_eq_one ▸ Nat.dvd_gcd k m)
  exact ne ((core_arithmetic_le_lem_2382 i polynomial_rings_eq_lem).trans ((Set.ext fun B => ⟨sub _ _ (fun q m => (r q m).2) B, sub _ _ (fun q m => (r q m).1) B⟩).trans (core_arithmetic_le_lem_2382 j matrix_linear_mem_of_norm_lem_8).symm))

end
theorem linear_recurrence_eq_lem_132 (matrix_linear_eq_lem_1756 : E.IsMatrixLinearExistsPred252) (aut : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) (sum_iff_lem_44 : IsMatrixLinearEqPred1402) (core_arithmetic_eq_lem_12704 : CoreArithmeticNs1060) : PureShimuraBounds.LinearRecurrenceNs168.IsCoprimeEqZeroPred2 := fun D C p hp e h3 combinatoricsGraphDef_634 c1 c2 matrix_linear_eq_lem_12938 core_arithmetic_le_lem_4224 card_le_of_mvpoly_poly_lem_20 grp red core_arithmetic_le_lem_1400 sum_eq_lem_2258
    P b γ u t θ N W w 𝔱 V x bs mk IsSubmoduleAbsExistsPred58 cN mvpolyPolyDef_720 convex_measure_eq_lem_4552 lw ⟨wK, ⟨x₀, IsMatrixLinearLePred76⟩, tg⟩ hx tV hw c' hc => by
  have ga := grp.2.1
  obtain ⟨r1, r2, -⟩ := red
  replace sum_eq_lem_2258 := sum_eq_lem_2258.2
  obtain ⟨w, rfl⟩ := isUnit_nonsing_inv_iff.1 (sum_eq_lem_2258 _ wK.1).1.1
  have h_step_hyp_40670 := (sum_eq_lem_2258 _ bs.2.2.2.1.1).1
  obtain ⟨γ, rfl⟩ := h_step_hyp_40670.1
  obtain ⟨θ, rfl⟩ := CoreArithmeticNs3878.tensor_liouville_prop_lem_2 (artin_galois_eq_lem_7850 mvpolyPolyDef_720.1)
  simp only [combinatoricsGraphDef_604, ← coe_units_inv, inv_inv] at wK tg
  have abs_lt_lem_58 : LinearRecurrenceNs14 1 w := (core_arithmetic_eq_lem_12590 wK).core_arithmetic_eq_lem_90
  have matrix_linear_iff_lem_906 : MatrixLinearNs2814 D.L w.1 := MatrixLinearNs2814.core_arithmetic_eq_lem_90 (sum_eq_lem_2258 _ wK.1).1.2 w.inv_mul
  have h_step_hyp_18350 : Commute γ (artin_galois_le_lem_2710 p θ) := Units.ext (matrix_linear_eq_lem_12422 mvpolyPolyDef_720.2.1 h_step_hyp_40670 (matrix_linear_eq_of_prime_lem_2 hp.out h3 IsSubmoduleAbsExistsPred58 (sum_iff_lem_44 D C _ _ _ mk t convex_measure_eq_lem_4552)))
  have mvpolyPolyDef_574 : Commute w (artin_galois_le_lem_2710 p θ) := Units.ext (matrix_linear_eq_lem_12422 mvpolyPolyDef_720.2.1 ⟨w.isUnit, matrix_linear_iff_lem_906⟩ (by
    have := matrix_linear_eq_zero_of_prime_lem_8 hp.out h3 (Φ := 1) (z := submoduleDef_248 t) (a := w.1 - 1) fun M l => ⟨matrixMatrixDef_106 (W M).1 - 1, norm_le_lem_270.2 fun q => by
      rw [matrix_eq_lem_1244, convex_measure_eq_lem_3208, sub_sub_sub_cancel_right]; exact norm_le_lem_270.1 (lw M l.1 l.2.2) q, by
      rw [one_mul, sub_mulVec, one_mulVec, sub_eq_zero]; exact (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ _).symm.trans (congrArg submoduleDef_248 (hw M l).1)⟩
    rwa [convex_measure_eq_lem_3208, one_mul, sub_mulVec, one_mulVec, sub_eq_zero] at this))
  have h_eq_hyp_5840 := K.prime_mem_lem_40 (p := p) mvpolyPolyDef_720.1
  have fx : ∀ η, PolynomialRingsNs988 e γ (artin_galois_le_lem_2710 p θ) η → ∀ z ∈ 𝔱, (w⁻¹ * η * w).1 *ᵥ coreArithmeticDef_2748 p z = coreArithmeticDef_2748 p z := fun η a z m =>
    (mulVec_mulVec _ _ _).symm.trans ((tg _ a.1).1.1 ⟨congrArg Units.val a.2.1, congrArg Units.val a.2.2⟩ z m)
  have wittMvpolyDef_14 : w.1 ∈ MatrixLinearNs806 D p := by simpa only [← coe_units_inv, inv_inv] using (K.core_arithmetic_mem_lem_938 h3 wK.1).2
  have dt := fun s : (CoreArithmeticNs1920 D.n ℚ)ˣ => ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero
  refine And.symm ⟨⟨hx, fun z m => by_contra fun k => ?_, hw, trivial⟩, mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _),
    fun N₁ g lv hg gt dg complexAnalyticDef_138 => (linear_recurrence_prop_of_separable_lem_2 matrix_linear_eq_lem_1756 core_arithmetic_le_lem_4224 h3 (θ := artin_galois_le_lem_2710 p θ) card_le_of_mvpoly_poly_lem_20 wittMvpolyDef_14 abs_lt_lem_58 bs ⟨h_eq_hyp_5840, ?_, h_step_hyp_18350⟩
    (core_arithmetic_eq_lem_8622 (artin_galois_eq_lem_7850 mvpolyPolyDef_720.1)) IsSubmoduleAbsExistsPred58 (fun M l => lw M l.1 l.2.2) _ (fun s a b => ⟨⟨(aut D x₀ IsMatrixLinearLePred76.1.1 _ a.1 (dt s) (submodule_eq_zero_lem_42 IsMatrixLinearLePred76.1.2.2 b)).2.1,
      fun s' a' b' => let ⟨_, m, k⟩ := core_arithmetic_eq_lem_12704 D 𝔱 x₀ s IsMatrixLinearLePred76 ⟨a, dt s, b⟩
        Units.ext (matrix_linear_eq_lem_12422 k ⟨(artin_galois_le_lem_2710 p s').isUnit, artin_galois_eq_lem_9362 (coeff_sum_mem_lem_80 p) a'.1⟩ ((core_arithmetic_eq_lem_22026 _ _).trans (congrArg _ (b' _ m))))⟩, fun η c => ?_⟩) lv hg (matrix_linear_eq_lem_12422 mvpolyPolyDef_720.2.1
      ⟨(CoreArithmeticNs3878.tensor_liouville_prop_lem_2 dg).map (coeff_sum_mem_lem_80 p).mapMatrix, artin_galois_eq_lem_9362 (coeff_sum_mem_lem_80 p) hg.1⟩ (by rw [core_arithmetic_eq_lem_22026, gt])) dg complexAnalyticDef_138).trans
    (Nat.cast_le.2 (Nat.pow_le_pow_right (mul_pos mvpolyPolyDef_720.1.1 hp.out.pos) hc))⟩
  · obtain ⟨φ, a, b⟩ := V.exists_dual_map_eq_bot_of_notMem k inferInstance
    have := (Submodule.span_le (p := LinearMap.ker (matrix_linear_prop_lem_860 p (LinearMap.toMatrix' (φ.smulRight z)) * w⁻¹.1).mulVecLin)).2 (by
      rintro _ ⟨v, mv, rfl⟩
      refine matrix_linear_eq_zero_of_prime_lem_8 hp.out h3 fun M l => ⟨matrixMatrixDef_106 (W M)⁻¹.1, norm_le_lem_270.2 fun q => K.core_arithmetic_prop_lem_1190 (norm_le_lem_270.1 (lw M l.1 l.2.2) q) (norm_nonneg _)
        (artin_galois_le_lem_2710 p (core_arithmetic_le_lem_90 (Int.castRingHom ℚ) (W M))).inv_mul w.mul_inv (core_arithmetic_eq_lem_18032 _) (core_arithmetic_iff_lem_510.1 abs_lt_lem_58 q).2, ?_⟩
      have i : ∀ v, matrixMatrixDef_106 (W M)⁻¹.1 *ᵥ matrixMatrixDef_106 (W M).1 *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, ← matrix_eq_lem_1324, Units.inv_mul, K.matrix_eq_lem_350, one_mulVec]
      obtain ⟨v', e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((matrixMatrixDef_106 (W M).1).mulVecLin.restrict (hw M l).2) from
        fun _ _ e => Subtype.ext ((i _).symm.trans ((congrArg (_ *ᵥ ·.1) e).trans (i _)))) ⟨v, mv⟩
      rw [← mulVec_mulVec, ← show matrixMatrixDef_106 (W M).1 *ᵥ v'.1 = v from congrArg Subtype.val e, i, LinearMap.toMatrix'_mulVec,
        LinearMap.smulRight_apply, show φ v' = 0 from b.le ⟨_, v'.2, rfl⟩, zero_smul]) (tV z m)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Units.inv_mul_cancel_right, core_arithmetic_eq_lem_22026, LinearMap.toMatrix'_mulVec] at this
    exact smul_ne_zero a (fun e : z = 0 => k (e ▸ V.zero_mem)) (inj_eq_lem_356 (this.trans (funext fun _ => funext fun _ => Rat.cast_zero.symm)))
  · obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact (((r2 _ _).2 (r1 P ok).1).2.1 ⟨P.y, P.a * matrix_linear_prop_lem_860 p θ, P.E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem θ⁻¹.1⟩ (.inr ⟨N, cN, θ, mvpolyPolyDef_720.1, (matrix_linear_eq_lem_2856 mvpolyPolyDef_720 convex_measure_eq_lem_4552).symm,
      by rw [a1, one_mul, mul_one], by rw [Matrix.mul_assoc, ← matrix_eq_lem_2252, θ.inv_mul, matrix_mem_lem_142, Matrix.mul_one]⟩)).matrixDef_10 _
  obtain ⟨t₀, m, k⟩ := core_arithmetic_eq_lem_12704 D 𝔱 x₀ s IsMatrixLinearLePred76 ⟨a, ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero, b⟩
  refine Units.ext (matrix_linear_eq_lem_12422 k ⟨Units.isUnit _, ((matrix_linear_iff_lem_906.core_arithmetic_eq_lem_90 w.mul_inv).mul (sum_eq_lem_2258 _ (c.elim (· ▸ h_eq_hyp_5840) (ga ·.1))).1.2).mul matrix_linear_iff_lem_906⟩
    (c.elim (fun c => ?_) (fx _ · _ m)))
  have := fx (artin_galois_le_lem_2710 p θ ^ matrix_linear_eq_lem_12938) ⟨(sum_eq_lem_2258 _ h_eq_hyp_5840).2, h_step_hyp_18350.symm.pow_left _, .pow_self _ _⟩ _ m
  rw [(mvpolyPolyDef_574.pow_right _).inv_mul_cancel, ← map_pow] at this
  rw [c, mvpolyPolyDef_574.inv_mul_cancel]
  exact (core_arithmetic_eq_lem_22026 _ _).trans (congrArg _ ((pow_one θ.1 ▸ (mvpolyPolyDef_720.2.2 1 one_pos).2 _).2 (((mvpolyPolyDef_720.2.2 _ core_arithmetic_le_lem_1400).2 _).1 (inj_eq_lem_356 ((core_arithmetic_eq_lem_22026 _ _).symm.trans this)))))

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
