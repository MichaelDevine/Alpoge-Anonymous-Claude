import Proofs.CoreArithmetic.MatrixLinearNs2MatrixEq2098
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.MatrixLinearNs2
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R] {Λ : ArtinGaloisFramesNs l} {A : Subring R} {Ψ h_step_hyp_19362 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : CoreArithmeticNs1920 n R}

open IsLocalRing
variable (H Λ R) in
def IsCoreArithmeticExistsPred130 : Prop := ∀ ν, ∀ g ∈ G H Λ (⊤ : Subring R), IsUnit (lead H ν g) →
  ∃ u ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring R) (-ν), ∃ u' ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring R) ν, ∃ m ∈ G H (polynomial_rings_eq_lem_776 Λ ν) (⊤ : Subring R), g = u * m * u'
theorem core_arithmetic_le_lem_408 {c : ℕ} (h : IsUnit (c.factorial : R)) : ConvexMeasureSitesNs2 c (⊤ : Subring R) := let ⟨b, hb⟩ := h.exists_left_inv; ⟨b, trivial, hb⟩
theorem polynomial_rings_le_lem_838 {c c' : ℕ} (h : c ≤ c') (u : IsUnit (c'.factorial : R)) : IsUnit (c.factorial : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) u
theorem finrank_submodule_le_lem_28 (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) (σ : Std H) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R] [IsLocalRing R],
    IsUnit (c.factorial : R) → CoreArithmeticNs654 H R ∧ ∀ Λ, IsCoreArithmeticExistsPred130 H R Λ := by
  obtain ⟨c1, h1⟩ := MatrixLinearStruct130 σ
  obtain ⟨c2, -, h2⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 n l H σ
  refine ⟨c1 + c2, fun c hc R _ _ u => ?_⟩
  have γ := h1 c (by omega) R u
  refine ⟨γ, fun Λ ν g hg => (h2 Λ R (core_arithmetic_le_lem_408 (polynomial_rings_le_lem_838 (by omega) u)) ν g ⟨?_, matrix_linear_mem_lem_466 γ.toArtinGaloisNs636 hg⟩).2 inferInstance hg⟩
  obtain ⟨g', -, e⟩ := matrix_linear_exists_lem_162 γ.toArtinGaloisNs636 hg
  exact ⟨⟨g, g', e, mul_eq_one_comm.1 e⟩, rfl⟩
theorem matrix_eq_lem_2896 [IsLocalRing R] (e : g * g' = 1) (h : ∀ a b, (H.wt a - H.wt b) ⬝ᵥ ν < 0 → ¬IsUnit (g a b)) : IsUnit (lead H ν g) := by
  have d := twoBlockTriangular_det ((residue R).mapMatrix g) (fun a => 0 ≤ H.wt a ⬝ᵥ ν) fun a p b q =>
    (residue_eq_zero_iff _).2 (h a b (by
      have p' : ¬0 ≤ H.wt a ⬝ᵥ ν := p
      have q' : 0 ≤ H.wt b ⬝ᵥ ν := q
      rw [sub_dotProduct]; omega))
  have u : IsUnit ((residue R).mapMatrix g).det := by rw [← RingHom.map_det]; exact (isUnit_det_of_right_inverse e).map _
  rw [d] at u
  refine (residue_ne_zero_iff_isUnit _).1 ?_
  rw [lead, RingHom.map_det]
  exact (isUnit_of_mul_isUnit_left u).ne_zero
theorem core_arithmetic_eq_zero_lem_282 (γ : ArtinGaloisNs636 H R) (h : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν) {a b} (e : a ≠ b) (f : (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0) : g a b = 0 := by
  have := ((core_arithmetic_iff_lem_422 γ).1 h).2 a b fun z => f.not_gt z.2
  rwa [Matrix.sub_apply, one_apply_ne e, sub_zero] at this
theorem core_arithmetic_mem_lem_164 (h : g ∈ CoreArithmeticNs3786 H Λ A ν) : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν :=
  matrix_linear_prop_lem_938 (P := (· ∈ CoreArithmeticNs3786 H Λ ⊤ ν)) (one_mem _) (fun _ _ b _ _ => matrix_linear_mem_lem_2126 b.1 b.2 trivial) (fun _ _ => mul_mem) h
theorem core_arithmetic_iff_lem_902 {v} : v ∈ polynomial_rings_eq_lem_776 Λ ν ↔ v ∈ Λ ∧ v ⬝ᵥ ν = 0 := Iff.rfl
theorem core_arithmetic_mem_lem_658 (r : PolynomialRingsNs1660 H Λ ν) (h : g ∈ G H (polynomial_rings_eq_lem_776 Λ ν) A) : g ∈ T H A :=
  matrix_linear_prop_lem_2156 (Λ := polynomial_rings_eq_lem_776 Λ ν) (P := (· ∈ T H A)) (fun u a => coeff_iff_lem_50.2 ⟨u, a, rfl⟩)
    (fun i a b _ _ => (r i a (core_arithmetic_iff_lem_902.1 b).1 (core_arithmetic_iff_lem_902.1 b).2).elim) (fun _ _ => mul_mem) h
theorem CoreArithmeticNs654.core_arithmetic_exists_lem_488 [IsLocalRing R] (γ : CoreArithmeticNs654 H R) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsCoreArithmeticExistsPred130 H R Λ) (hμ : PolynomialRingsNs1660 H Λ μ) (hν : PolynomialRingsNs1660 H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ μ, ∃ s ∈ CombinatoricsGraphNs300 H Λ ⊤, ∃ v ∈ CoreArithmeticNs3786 H Λ ⊤ (-ν), ∃ t ∈ T H ⊤, ∃ v' ∈ CoreArithmeticNs3786 H Λ ⊤ ν, g = u * s * (v * t * v') := by
  obtain ⟨u, a, s, b, y, ⟨core_arithmetic_le_lem_1694, y2⟩, rfl⟩ := γ.combinatorics_graph_exists_lem_246 hμ hν (J := {y | y ∈ G H Λ ⊤ ∧ (residue R).mapMatrix y ∈ CoreArithmeticNs3786 H Λ ⊤ ν})
    ⟨one_mem _, by rw [map_one]; exact one_mem _⟩ (fun i a p q r y hy => ⟨mul_mem (matrix_linear_le_lem_2054 p q trivial) hy.1, by
      rw [map_mul, matrix_eq_lem_446 _ γ.two]
      refine r.elim (fun r => mul_mem (matrix_linear_mem_lem_2126 q r trivial) hy.2) fun r => ?_
      rw [(residue_eq_zero_iff _).2 r, matrix_linear_ne_zero_lem_14, one_mul]; exact hy.2⟩) hg
  obtain ⟨y', -, e⟩ := matrix_linear_exists_lem_162 γ.toArtinGaloisNs636 core_arithmetic_le_lem_1694
  obtain ⟨v, v1, v', v2, t, t1, rfl⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 ν y core_arithmetic_le_lem_1694 (matrix_eq_lem_2896 e fun a b f => (residue_eq_zero_iff _).1
    (core_arithmetic_eq_zero_lem_282 (γ.map (residue R)).toArtinGaloisNs636 y2 (fun z => by simp [z] at f) f.le))
  exact ⟨u, a, s, b, v, v1, t, core_arithmetic_mem_lem_658 hν t1, v', v2, rfl⟩
section
variable (h2 : IsUnit (2 : A)) {M : CoreArithmeticNs1920 n A}
include h2
theorem matrix_mem_lem_128 (h : M ∈ CoreArithmeticNs3786 H Λ ⊤ ν) : A.subtype.mapMatrix M ∈ CoreArithmeticNs3786 H Λ A ν := (matrix_eq_lem_1388 A h2 _).le ⟨M, h, rfl⟩
theorem matrix_linear_mem_lem_1398 (h : M ∈ G H Λ ⊤) : A.subtype.mapMatrix M ∈ G H Λ A := (core_arithmetic_eq_of_inj_lem_56 A h2 _).le ⟨M, h, rfl⟩
theorem matrix_mem_lem_260 (h : M ∈ CombinatoricsGraphNs300 H Λ ⊤) : A.subtype.mapMatrix M ∈ CombinatoricsGraphNs300 H Λ A :=
  let ⟨a, w, b, c⟩ := h; ⟨matrix_linear_mem_lem_1398 h2 a, w, fun s t f => congrArg Subtype.val (b s t f), c⟩
theorem matrix_exists_lem_8 (h : g ∈ G H Λ A) : ∃ M ∈ G H Λ (⊤ : Subring A), g = A.subtype.mapMatrix M :=
  let ⟨M, a, b⟩ := (core_arithmetic_eq_of_inj_lem_56 A h2 Λ).ge h; ⟨M, a, b.symm⟩
end
section
variable [IsLocalRing A] (γ : CoreArithmeticNs654 H A) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsCoreArithmeticExistsPred130 H A Λ)
include γ matrix_linear_mem_of_mvpoly_poly_lem_134
theorem CoreArithmeticNs654.core_arithmetic_exists_lem_40 (hμ : PolynomialRingsNs1660 H Λ μ) (hν : PolynomialRingsNs1660 H Λ ν) (hg : g ∈ G H Λ A) :
    ∃ u ∈ CoreArithmeticNs3786 H Λ A μ, ∃ s ∈ CombinatoricsGraphNs300 H Λ A, ∃ v ∈ CoreArithmeticNs3786 H Λ A (-ν), ∃ t ∈ T H A, ∃ v' ∈ CoreArithmeticNs3786 H Λ A ν, g = u * s * (v * t * v') := by
  obtain ⟨M, a, rfl⟩ := matrix_exists_lem_8 γ.two hg
  obtain ⟨u, a1, s, a2, v, a3, t, polynomial_rings_le_lem_1128, v', polynomial_rings_le_lem_1056, rfl⟩ := γ.core_arithmetic_exists_lem_488 matrix_linear_mem_of_mvpoly_poly_lem_134 hμ hν a
  exact ⟨_, matrix_mem_lem_128 γ.two a1, _, matrix_mem_lem_260 γ.two a2, _, matrix_mem_lem_128 γ.two a3, A.subtype.mapMatrix t, (matrix_eq_lem_952 A).le ⟨t, polynomial_rings_le_lem_1128, rfl⟩, _,
    matrix_mem_lem_128 γ.two polynomial_rings_le_lem_1056, by simp only [map_mul]⟩
theorem CoreArithmeticNs654.matrix_linear_eq_of_matrix_lem_4 (hg : g ∈ G H Λ A) (h : ∀ a b, (H.wt a - H.wt b) ⬝ᵥ ν < 0 → ∀ r ∈ A, g a b * r ≠ 1) :
    ∃ u ∈ CoreArithmeticNs3786 H Λ A (-ν), ∃ m ∈ G H (polynomial_rings_eq_lem_776 Λ ν) A, ∃ u' ∈ CoreArithmeticNs3786 H Λ A ν, g = u * m * u' := by
  obtain ⟨M, a, rfl⟩ := matrix_exists_lem_8 γ.two hg
  obtain ⟨M', -, e⟩ := matrix_linear_exists_lem_162 γ.toArtinGaloisNs636 a
  obtain ⟨v, v1, v', v2, t, t1, rfl⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 ν M a (matrix_eq_lem_2896 e fun a b f z => let ⟨r, r1, r2⟩ := core_arithmetic_exists_lem_974 z; h a b f r r1 r2)
  exact ⟨_, matrix_mem_lem_128 γ.two v1, _, matrix_linear_mem_lem_1398 γ.two t1, _, matrix_mem_lem_128 γ.two v2, by simp only [map_mul]⟩
end

variable {ϖ : Rˣ} {r : ℤ}
theorem core_arithmetic_iff_lem_958 (h : ϖ.1 ∈ A) (hr : 0 ≤ r) : (ϖ ^ r).1 ∈ A := by
  lift r to ℕ using hr; rw [_root_.zpow_natCast, Units.val_pow_eq_pow_val]; exact pow_mem h _
theorem artin_galois_iff_lem_796 (h : ϖ.1 ∈ A) (h' : ϖ⁻¹.1 ∉ A) : (ϖ ^ r).1 ∈ A ↔ 0 ≤ r := ⟨fun a => by_contra fun f => h' (by
  have := mul_mem a (core_arithmetic_iff_lem_958 h (r := -r - 1) (by omega))
  rwa [← Units.val_mul, ← _root_.zpow_add, show r + (-r - 1) = -1 by ring, _root_.zpow_neg_one] at this), core_arithmetic_iff_lem_958 h⟩
theorem combinatorics_graph_eq_lem_540 (ν) (ϖ : Rˣ) : H.tensorPower ν ϖ * H.tensorPower (-ν) ϖ = 1 := by rw [core_arithmetic_eq_lem_15122, add_neg_cancel]; simp [ArtinGaloisNs1828.tensorPower]
theorem core_arithmetic_mem_lem_1110 (ν) (ϖ : Rˣ) : H.tensorPower ν ϖ ∈ T H (⊤ : Subring R) := matrix_linear_iff_lem_662 (H := H) ν ϖ ▸ matrix_linear_mem_lem_2716 _
theorem CombinatoricsGraphNs4.tensorPower {w : coreArithmeticDef_664 l} (h : CombinatoricsGraphNs4 H w g) (e : ∀ v, w v ⬝ᵥ μ = v ⬝ᵥ ν) (ϖ : Rˣ) : g * H.tensorPower ν ϖ = H.tensorPower μ ϖ * g := Matrix.ext fun a b => by
  rw [ArtinGaloisNs1828.tensorPower, ArtinGaloisNs1828.tensorPower, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a = w (H.wt b)
  · rw [f, e, mul_comm]
  · rw [h a b f, zero_mul, mul_zero]
theorem matrix_exists_lem_138 (h : g ∈ G H Λ A) (k : ∀ v ∈ Λ, v ⬝ᵥ ν = 0) (ϖ : Rˣ) : g * H.tensorPower ν ϖ = H.tensorPower ν ϖ * g := Matrix.ext fun a b => by
  rw [ArtinGaloisNs1828.tensorPower, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a - H.wt b ∈ Λ
  · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (k _ f)), mul_comm]
  · rw [matrix_linear_mem_lem_1222 h a b f, zero_mul, mul_zero]
theorem det_sum_exists_lem (w : coreArithmeticDef_664 l) (ν : Fin l → ℤ) : ∃ μ, ∀ v, w v ⬝ᵥ μ = v ⬝ᵥ ν := by
  refine ⟨fun k => w.symm (Pi.single k 1) ⬝ᵥ ν, fun v => ?_⟩
  conv_rhs => rw [← w.symm_apply_apply v, pi_eq_sum_univ' (w v), map_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_dotProduct, smul_eq_mul]
variable (H Λ A) in
def CoreArithmeticNs286 (a b : CoreArithmeticNs1920 n R) : Prop := ∃ k ∈ G H Λ A, a = b * k
variable {a b c : CoreArithmeticNs1920 n R}
theorem CoreArithmeticNs286.rfl : CoreArithmeticNs286 H Λ A a a := ⟨1, one_mem _, (mul_one _).symm⟩
theorem CoreArithmeticNs286.core_arithmetic_eq_lem_216 (h : a = b) : CoreArithmeticNs286 H Λ A a b := h ▸ .rfl
theorem CoreArithmeticNs286.trans (h : CoreArithmeticNs286 H Λ A a b) (h' : CoreArithmeticNs286 H Λ A b c) : CoreArithmeticNs286 H Λ A a c :=
  let ⟨_, p, q⟩ := h; let ⟨_, p', q'⟩ := h'; ⟨_, mul_mem p' p, by rw [q, q', mul_assoc]⟩
theorem CoreArithmeticNs286.symm (h : CoreArithmeticNs286 H Λ A a b) (γ : ArtinGaloisNs636 H R) : CoreArithmeticNs286 H Λ A b a :=
  let ⟨_, p, q⟩ := h; let ⟨k, p', q'⟩ := matrix_linear_exists_lem_162 γ p; ⟨k, p', by rw [q, mul_assoc, q', mul_one]⟩
theorem CoreArithmeticNs286.mul (h : CoreArithmeticNs286 H Λ A a b) (c : CoreArithmeticNs1920 n R) : CoreArithmeticNs286 H Λ A (c * a) (c * b) := let ⟨k, p, q⟩ := h; ⟨k, p, by rw [q, mul_assoc]⟩
theorem zmodZmodDef_258 (h : ϖ.1 ∈ A) (hg : g ∈ U H A Ψ) (k : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0) :
    CoreArithmeticNs286 H Λ A (g * H.tensorPower ν ϖ) (H.tensorPower ν ϖ) := by
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_exists_lem_638 (g := H.tensorPower (-ν) ϖ) (G H Λ A) (fun i p q s t => ⟨_, matrix_linear_le_lem_2054 p (k i p q).1 (mul_mem (core_arithmetic_iff_lem_958 h (by
    have := (k i p q).2; rw [dotProduct_neg]; omega)) t), matrix_linear_eq_zero_lem_672 _ _ i s⟩) hg
  exact ⟨y, core_arithmetic_le_lem_1694, by rw [← one_mul g, ← combinatorics_graph_eq_lem_540 (H := H) ν ϖ, mul_assoc _ _ g, y2, mul_assoc, mul_assoc, mul_eq_one_comm.1 (combinatorics_graph_eq_lem_540 ν ϖ), mul_one]⟩
theorem core_arithmetic_exists_lem_652 (hg : g ∈ T H A) : CoreArithmeticNs286 H Λ A (g * H.tensorPower ν ϖ) (H.tensorPower ν ϖ) := ⟨g, matrix_linear_ne_zero_lem_222 hg, (core_arithmetic_eq_lem_3398 hg).tensorPower (fun _ => _root_.rfl) ϖ⟩
theorem CoreArithmeticNs654.core_arithmetic_exists_lem_608 (γ : CoreArithmeticNs654 H A) (c : MatrixLinearNs510 H i j m ν) (hm : IsUnit (m : A)) : ∃ b ∈ A, CombinatoricsGraphNs4 H (norm_le_lem_972 _ ν c.two) (x H i 1 * x H j b * x H i 1) := by
  obtain ⟨p, hp, up⟩ := det_eq_lem_278 γ.toArtinGaloisNs636 hm
  obtain ⟨r, r1, r2⟩ := core_arithmetic_exists_lem_974 up
  have matrix_linear_le_lem_238 : A.subtype p * r = 1 := r2
  exact ⟨-r, neg_mem r1, core_arithmetic_prop_lem_1438 (γ.map A.subtype).toArtinGaloisNs636 c (p := A.subtype p)
    (by simpa only [map_mul, map_ofNat, map_intCast] using congrArg A.subtype hp) (by linear_combination -matrix_linear_le_lem_238)⟩

end PureShimura.MatrixLinearNs1452.MatrixLinearNs2
