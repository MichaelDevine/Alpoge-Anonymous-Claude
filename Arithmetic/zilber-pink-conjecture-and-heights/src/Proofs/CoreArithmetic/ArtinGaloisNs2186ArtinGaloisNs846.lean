import Proofs.LinearRecurrence.CoreArithmeticNs2402MultiplicativeSpectrumPoint
import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLe206
import Proofs.CoreArithmetic.MatrixLinearNs2MatrixEq2098

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.ArtinGaloisNs2186
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (CoreArithmeticNs654)
variable {F : Type} [Field F] (O : ValuationSubring F) {a b c : Type} {n l : ℕ}
def ArtinGaloisNs846 (g : Matrix a b F) : Prop := ∀ i j, g i j ∈ O
def PolynomialRingsNs756 (E E' : Matrix (Fin n) b F) : Prop := ∃ k k' : CoreArithmeticNs1920 n F, ArtinGaloisNs846 O k ∧ ArtinGaloisNs846 O k' ∧ k' * k = 1 ∧ E' = k * E
variable {O} {E E' E'' : Matrix (Fin n) b F}
theorem ArtinGaloisNs846.mul [Fintype b] {g : Matrix a b F} {h : Matrix b c F} (u : ArtinGaloisNs846 O g) (v : ArtinGaloisNs846 O h) : ArtinGaloisNs846 O (g * h) := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (u i k) (v k j)
theorem ArtinGaloisNs846.add {g h : Matrix a b F} (u : ArtinGaloisNs846 O g) (v : ArtinGaloisNs846 O h) : ArtinGaloisNs846 O (g + h) := fun i j => add_mem (u i j) (v i j)
theorem ArtinGaloisNs846.core_arithmetic_prop_lem_12 {g h : Matrix a b F} (u : ArtinGaloisNs846 O g) (v : ArtinGaloisNs846 O h) : ArtinGaloisNs846 O (g - h) := fun i j => sub_mem (u i j) (v i j)
theorem ArtinGaloisNs846.smul {g : Matrix a b F} (u : ArtinGaloisNs846 O g) {x : F} (h : x ∈ O) : ArtinGaloisNs846 O (x • g) := fun i j => mul_mem h (u i j)
theorem core_arithmetic_eq_lem_8802 {d : Fin n → F} (h : ∀ i, d i ∈ O) : ArtinGaloisNs846 O (diagonal d) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, zero_mem _]
theorem matrix_linear_le_lem_66 : ArtinGaloisNs846 O (1 : CoreArithmeticNs1920 n F) := core_arithmetic_eq_lem_8802 fun _ => one_mem _
theorem PolynomialRingsNs756.core_arithmetic_eq_lem_114 : PolynomialRingsNs756 O E E := ⟨1, 1, matrix_linear_le_lem_66, matrix_linear_le_lem_66, one_mul _, (Matrix.one_mul _).symm⟩
theorem PolynomialRingsNs756.symm : PolynomialRingsNs756 O E E' → PolynomialRingsNs756 O E' E := fun ⟨k, k', u, v, e, r⟩ =>
  ⟨k', k, v, u, mul_eq_one_comm.1 e, by rw [r, ← Matrix.mul_assoc, e, Matrix.one_mul]⟩
theorem PolynomialRingsNs756.trans : PolynomialRingsNs756 O E E' → PolynomialRingsNs756 O E' E'' → PolynomialRingsNs756 O E E'' := fun ⟨k, k', u, v, e, r⟩ ⟨h, h', u', v', e', r'⟩ =>
  ⟨h * k, k' * h', u'.mul u, v.mul v', by rw [mul_assoc, ← mul_assoc h', e', one_mul, e], by rw [r', r, Matrix.mul_assoc]⟩
theorem PolynomialRingsNs756.mul [Fintype b] (h : PolynomialRingsNs756 O E E') (g : Matrix b c F) : PolynomialRingsNs756 O (E * g) (E' * g) :=
  let ⟨k, k', u, v, e, r⟩ := h; ⟨k, k', u, v, e, by rw [r, Matrix.mul_assoc]⟩
theorem PolynomialRingsNs756.smul (h : PolynomialRingsNs756 O E E') (x : F) : PolynomialRingsNs756 O (x • E) (x • E') :=
  let ⟨k, k', u, v, e, r⟩ := h; ⟨k, k', u, v, e, by rw [r, Matrix.mul_smul]⟩
theorem PolynomialRingsNs756.matrix_linear_eq_of_ideal_lem {x : F} (z : x ≠ 0) (h : PolynomialRingsNs756 O (x • E) (x • E')) : PolynomialRingsNs756 O E E' := by
  simpa only [inv_smul_smul₀ z] using h.smul x⁻¹
theorem core_arithmetic_eq_lem_13306 {W : Type} [CommRing W] {f : W →+* F} (h : ∀ w, f w ∈ O) {k : CoreArithmeticNs1920 n W} (u : IsUnit k) : PolynomialRingsNs756 O E (k.map f * E) :=
  let ⟨k', e⟩ := u.exists_left_inv
  ⟨k.map f, k'.map f, fun _ _ => h _, fun _ _ => h _, by rw [← Matrix.map_mul, e]; exact map_one f.mapMatrix, rfl⟩

variable {A A' g g' : CoreArithmeticNs1920 n F}
theorem proj (e : A' * A = 1) {x : Fin n → F} (hx : ∀ i, x i ∈ O) (S : Fin n → Prop) [DecidablePred S]
    (h : ∀ i j, S i → ¬ S j → ∃ c ∈ O, c * (x j - x i) = 1) (u : ArtinGaloisNs846 O (A * diagonal x * A')) :
    ArtinGaloisNs846 O (A * diagonal (fun i => if S i then 1 else 0) * A') := by
  have k : ∀ c ∈ O, ArtinGaloisNs846 O (A * diagonal (fun _ => c) * A') := fun c m => by
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, mul_one, Matrix.smul_mul, mul_eq_one_comm.1 e]; exact matrix_linear_le_lem_66.smul m
  let C : Subsemiring (Fin n → F) :=
    { carrier := {d | ArtinGaloisNs846 O (A * diagonal d * A')}
      mul_mem' := fun u v => by
        have := ArtinGaloisNs846.mul u v
        rwa [mul_assoc, ← mul_assoc A', ← mul_assoc A', e, one_mul, ← mul_assoc, mul_assoc A, diagonal_mul_diagonal] at this
      one_mem' := k 1 (one_mem _)
      add_mem' := fun u v => by have := ArtinGaloisNs846.add u v; rwa [← add_mul, ← mul_add, diagonal_add] at this
      zero_mem' := k 0 (zero_mem _) }
  let y : Fin n → C := fun i => ⟨x, u⟩ + ⟨_, k _ (neg_mem (hx i))⟩
  obtain ⟨r, s, t⟩ : IsCoprime (∏ i with S i, y i) (∏ j with ¬ S j, y j) :=
    .prod_left fun i hi => .prod_right fun j hj => by
      obtain ⟨c, m, q⟩ := h i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      exact ⟨⟨_, k c m⟩, ⟨_, k _ (neg_mem m)⟩, Subtype.ext (funext fun z => by
        show c * (x z + -x i) + -c * (x z + -x j) = 1
        linear_combination q)⟩
  have z : ∀ (T : Finset _) i, i ∈ T → (∏ j ∈ T, y j).1 i = 0 := fun T i m => by
    rw [SubmonoidClass.coe_finset_prod, Finset.prod_apply]
    exact Finset.prod_eq_zero m (add_neg_cancel _)
  have w : (fun i => if S i then 1 else 0) = (s * ∏ j with ¬ S j, y j).1 := funext fun i => by
    have q : r.1 i * (∏ i with S i, y i).1 i + s.1 i * (∏ j with ¬ S j, y j).1 i = 1 := congrFun (congrArg Subtype.val t) i
    show _ = s.1 i * (∏ j with ¬ S j, y j).1 i
    split_ifs with d
    · rwa [z _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, d⟩), mul_zero, zero_add, eq_comm] at q
    · rw [z _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, d⟩), mul_zero]
  exact w ▸ (s * ∏ j with ¬ S j, y j).2

variable {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ}
variable (H μ F) in
def MatrixLinearNs342 (w : ℤ) : CoreArithmeticNs1920 n F := diagonal fun i => if H.wt i ⬝ᵥ μ = w then 1 else 0
theorem matrix_mem_lem_102 (γ : ArtinGaloisNs636 H O.toSubring) (h : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (u : ArtinGaloisNs846 O g) : ArtinGaloisNs846 O g' := by
  obtain ⟨κ, k⟩ := ((isUnit_iff_isUnit_det _).2 γ.matrix_linear_mem_lem_2370).exists_left_inv
  have k' : κ.map O.toSubring.subtype * matrix_linear_mem_lem_2370 H.L F = 1 := by
    rw [← CoreArithmeticNs1734.CoreArithmeticNs2402.ideal_matrix_prime_exists_lem O.toSubring.subtype, ← Matrix.map_mul, k]; exact map_one O.toSubring.subtype.mapMatrix
  rw [← one_mul g', ← k', ← h.matrix_linear_mem_lem_2370 e, mul_assoc, mul_assoc, e, mul_one]
  exact ArtinGaloisNs846.mul (fun i j => (κ i j).2) (ArtinGaloisNs846.mul (fun i j => u j i) fun i j => intCast_mem O _)
theorem convexMeasureDef_422 (γ : CoreArithmeticNs654 H O.toSubring) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : MatrixLinearNs2814 H.L A) (e : A * A' = 1) (hk : g' ∈ G H ⊤ ⊤) (ia : ArtinGaloisNs846 O g)
    (e1 : A = g * g') (h1 : ArtinGaloisNs846 O (A * MatrixLinearNs342 F H μ 1 * A')) (h2 : ArtinGaloisNs846 O (A * MatrixLinearNs342 F H (-μ) 1 * A')) :
    ∃ m m', MatrixLinearNs2814 H.L m' ∧ m' * m = 1 ∧ m' ∈ PolynomialRingsNs1658 H F (polynomial_rings_eq_lem_776 ⊤ μ) ∧ ArtinGaloisNs846 O (A * m) ∧ ArtinGaloisNs846 O (m' * A') := by
  have δ := (γ.map O.toSubring.subtype).toArtinGaloisNs636
  have hP : ∀ j, ArtinGaloisNs846 O (A * MatrixLinearNs342 F H μ (H.wt j ⬝ᵥ μ) * A') := fun j => by
    have := abs_le.1 (w j)
    obtain q | q | q : H.wt j ⬝ᵥ μ = 1 ∨ H.wt j ⬝ᵥ μ = -1 ∨ H.wt j ⬝ᵥ μ = 0 := by omega
    · rwa [q]
    · simpa only [q, MatrixLinearNs342, dotProduct_neg, neg_eq_iff_eq_neg] using h2
    · have := (matrix_linear_le_lem_66.core_arithmetic_prop_lem_12 h1).core_arithmetic_prop_lem_12 h2
      rw [← e, ← sub_mul, ← sub_mul, ← mul_one_sub, ← mul_sub, MatrixLinearNs342, MatrixLinearNs342, ← diagonal_one, diagonal_sub, diagonal_sub] at this
      convert this using 3
      refine congrArg diagonal (funext fun i => ?_)
      have := abs_le.1 (w i)
      rw [q, dotProduct_neg]
      split_ifs <;> first | omega | simp
  obtain ⟨ρ, abelianHeightsDef_526, r1, -⟩ := γ.submodule_eq_lem_354.refine μ
  obtain ⟨k', hk', IsCoreArithmeticLePred110, -⟩ := δ.matrix_linear_exists_lem_162 hk
  obtain ⟨u, hu, t, ht, k₀, hk₀, rfl⟩ := γ.matrix_exists_lem_156 (μ := ρ) (fun i a _ => abelianHeightsDef_526 i a) hk'
  have z : ∀ v ∈ polynomial_rings_eq_lem_776 ⊤ μ, v ∈ (⊤ : ArtinGaloisFramesNs l) ∧ v ⬝ᵥ μ = 0 := fun v => MatrixLinearNs2.core_arithmetic_iff_lem_902.1
  obtain ⟨m, hm, N, hN, e2⟩ := δ.core_arithmetic_exists_lem_480 z (mul_mem (δ.core_arithmetic_ne_zero_lem_360 z (fun v a b => MatrixLinearNs2.core_arithmetic_iff_lem_902.2 ⟨a, b⟩) r1 hu) (δ.core_arithmetic_eq_zero_lem_90 z (matrix_linear_ne_zero_lem_222 ht)))
  obtain ⟨k₁, hk₁, linear_recurrence_eq_lem_486, -⟩ := δ.matrix_linear_exists_lem_162 hk₀
  obtain ⟨m', hm', m1, log_sum_prod_exists_lem⟩ := δ.matrix_linear_exists_lem_162 hm
  have b : ArtinGaloisNs846 O (A * (m * N)) := by
    rw [← e2, e1, mul_assoc, ← mul_one (u * t), ← linear_recurrence_eq_lem_486, ← mul_assoc (u * t), ← mul_assoc g', IsCoreArithmeticLePred110, one_mul]
    exact ia.mul (matrix_linear_mem_lem_2114 γ.two hk₁)
  have c1 : ∀ s, MatrixLinearNs342 F H μ s * m = m * MatrixLinearNs342 F H μ s := fun s => Matrix.ext fun i j => by
    rw [MatrixLinearNs342, mul_diagonal, diagonal_mul, mul_comm]
    by_cases c : H.wt i - H.wt j ∈ polynomial_rings_eq_lem_776 ⊤ μ
    · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (z _ c).2)]
    · rw [MatrixLinearNs2.matrix_linear_mem_lem_1222 hm i j c, zero_mul, zero_mul]
  have core_arithmetic_le_lem_4728 : ArtinGaloisNs846 O (A * m) := fun i j => by
    have := (hP j).mul b i j
    rw [mul_assoc, ← mul_assoc A', mul_eq_one_comm.1 e, one_mul, mul_assoc, ← mul_assoc _ m, c1, mul_assoc, ← mul_assoc,
      Matrix.mul_apply] at this
    rw [← mul_one (A * m), Matrix.mul_apply]
    convert this using 3 with s
    rw [MatrixLinearNs342, diagonal_mul]
    split_ifs with c
    · rw [one_mul, eq_comm, ← sub_eq_zero]
      exact (δ.matrix_linear_iff_lem_258.1 hN).2 s j fun q => by have := q.2; rw [sub_dotProduct, c] at this; omega
    · rw [zero_mul]
      exact one_apply_ne fun q => c (q ▸ rfl)
  exact ⟨m, m', (δ.matrix_linear_le_lem_1216 hm').1, log_sum_prod_exists_lem, MatrixLinearNs2.matrix_linear_mem_lem_1222 hm', core_arithmetic_le_lem_4728, matrix_mem_lem_102 γ.toArtinGaloisNs636 (h.mul (δ.matrix_linear_le_lem_1216 hm).1) (MatrixLinearNs2.matrix_linear_exists_lem_1462 e m1) core_arithmetic_le_lem_4728⟩
def absDef_488 : Prop := CoreArithmeticNs1734.MatrixLinearStruct116 fun p n _ H μ _ _ => ∀ (F : Type) [Field F] (O : ValuationSubring F),
  (∀ d : ℕ, d.Coprime p → IsUnit (d : O.toSubring)) → ArtinGaloisNs636 H O.toSubring ∧ ∀ A A' : CoreArithmeticNs1920 n F, MatrixLinearNs2814 H.L A → A * A' = 1 →
    ArtinGaloisNs846 O (A * MatrixLinearNs342 F H μ 1 * A') → ArtinGaloisNs846 O (A * MatrixLinearNs342 F H (-μ) 1 * A') →
    ∃ m m', MatrixLinearNs2814 H.L m' ∧ m' * m = 1 ∧ m' ∈ PolynomialRingsNs1658 H F (polynomial_rings_eq_lem_776 ⊤ μ) ∧ ArtinGaloisNs846 O (A * m) ∧ ArtinGaloisNs846 O (m' * A')
theorem mvpoly_poly_eq_zero_of_prime_val_lem : absDef_488 := fun n l H σ => by
  obtain ⟨c, c0, h⟩ := core_arithmetic_mem_lem_478 n l H σ
  obtain ⟨c', h'⟩ := MatrixLinearNs2.MatrixLinearStruct130 σ
  obtain ⟨𝒟, -, h⟩ := h ⊤
  refine ⟨c + c', by omega, fun _ p μ hp k w F _ O u => ?_⟩
  have v : ∀ c < p, IsUnit (c.factorial : O.toSubring) := fun c k => u _ (hp.coprime_factorial_of_lt k).symm
  have γ := h' c' le_rfl _ (v c' (by omega))
  obtain ⟨r, m, q⟩ := MatrixLinearNs2.core_arithmetic_exists_lem_974 (v c (by omega))
  replace q : r * c.factorial = 1 := by simpa [mul_comm] using q
  refine ⟨γ.toArtinGaloisNs636, fun A A' a e => ?_⟩
  obtain ⟨δ, ⟨-, k, hk, s⟩, -⟩ := (h F ⟨r, trivial, q⟩ A).1 ⟨⟨⟨A, A', e, mul_eq_one_comm.1 e⟩, rfl⟩, a⟩
  exact convexMeasureDef_422 γ w a e (matrix_linear_eq_lem_10742 (γ.map O.toSubring.subtype).two ▸ hk) (ArtinGaloisNs846.smul (g := δ.map Int.cast) (fun _ _ => intCast_mem O _) m)
    (by rw [Matrix.smul_mul, ← s, smul_smul, q, one_smul])
theorem core_arithmetic_prop_of_matrix_inj_lem {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (artin_galois_mem_lem_526 : Function.Injective f) {M : CoreArithmeticNs1920 n R}
    (h : MatrixLinearNs2814 H.L (f.mapMatrix M)) : MatrixLinearNs2814 H.L M :=
  polynomial_rings_prop_lem_102 fun i => sub_eq_zero.1 (Matrix.map_injective artin_galois_mem_lem_526 (show f.mapMatrix _ = f.mapMatrix _ by rw [matrix_eq_lem_306, h, sub_self, map_zero]))

end PureShimura.ArtinGaloisNs1838.ArtinGaloisNs2186
