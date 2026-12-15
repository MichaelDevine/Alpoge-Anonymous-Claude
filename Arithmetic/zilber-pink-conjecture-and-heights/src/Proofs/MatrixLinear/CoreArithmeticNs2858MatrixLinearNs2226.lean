import Proofs.TensorLiouville.WMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs2858
open PureShimura PureShimura.BinaryPolynomial PureShimura.BinaryPolynomial.W Matrix Module PureShimura.L
open PureShimura.Lie (Sub matrix_linear_le_of_matrix_lem_2)

variable {n c₀ : ℕ} {L : MatrixMatrixSumStruct n} {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {O : ValuationSubring K} {β c y : K} {U : CoreArithmeticNs3798 n K}
def MatrixLinearNs2226 (d : Loc L ι c₀ O β U) : Prop := ∀ c (h : c ≠ 0) (E : Matrix ι ι K), IsMatrixMemPred10 O E → E * E = E → ∀ g : ι → d.Γ,
  (∀ γ : d.Γ, ∃ j, (1 - E) * ((g j)⁻¹ * γ).1.2.1 * E ∈ matrix_linear_le_lem_2338 O h ∧ (1 - E) * (γ⁻¹ * g j).1.2.1 * E ∈ matrix_linear_le_lem_2338 O h) →
    ∀ x ∈ U, IsMatrixMemPred10 O (d.ρ x) → (1 - E) * β • d.ρ x * E ∈ matrix_linear_le_lem_2338 O h
theorem MatrixLinearNs2226.up {d : Loc L ι c₀ O β U} (s : MatrixLinearNs2226 d) (m : c ∈ O) : MatrixLinearNs2226 (up d m) := fun t h E i e g a x p q => by
  rw [mul_smul, mul_smul_comm, smul_mul_assoc]
  exact Submodule.smul_mem _ (⟨c, m⟩ : O) (s t h E i e g a x p q)
section
variable (O U) (V : CoreArithmeticNs3798 n K) (ρ : IsPolynomialRingsEqPred490 n K →ₗ[K] Matrix ι ι K)
def CoreArithmeticNs4008 (g : CoreArithmeticNs1920 n K) (h : Matrix ι ι K) : Prop := IsMatrixMemPred10 O g ∧ IsMatrixMemPred10 O h ∧ ∀ x ∈ U, g *ᵥ x ∈ U ∧ (x ∈ V → g *ᵥ x ∈ V) ∧
  h * ρ x = ρ (g *ᵥ x) * h
def MatrixLinearNs1586 (h h' : Matrix ι ι K) : Prop := h * h' = 1 ∧ ∃ g g', g * g' = 1 ∧ CoreArithmeticNs4008 O U V ρ g h ∧ CoreArithmeticNs4008 O U V ρ g' h'
def CoreArithmeticNs428 (c : K) (A : Matrix ι ι K) : Prop := ∀ i j, O.valuation (A i j) < O.valuation c
def IsMatrixExistsPred178 (β : K) : Prop := ∀ c ≠ 0, ∀ E : Matrix ι ι K, IsMatrixMemPred10 O E → E * E = E → ∀ s s' : ι → Matrix ι ι K,
  (∀ j, MatrixLinearNs1586 O U V ρ (s j) (s' j)) → (∀ h h', MatrixLinearNs1586 O U V ρ h h' → ∃ j, CoreArithmeticNs428 O c ((1 - E) * (s' j * h) * E) ∧
    CoreArithmeticNs428 O c ((1 - E) * (h' * s j) * E)) → ∀ x ∈ U, IsMatrixMemPred10 O (ρ x) → CoreArithmeticNs428 O c ((1 - E) * β • ρ x * E)
variable {O U V ρ}
theorem CoreArithmeticNs4008.mul {g g' h h'} (p : CoreArithmeticNs4008 O U V ρ g h) (q : CoreArithmeticNs4008 O U V ρ g' h') : CoreArithmeticNs4008 O U V ρ (g * g') (h * h') :=
  ⟨O.toSubring.matrix.mul_mem p.1 q.1, O.toSubring.matrix.mul_mem p.2.1 q.2.1, fun x m => by
    obtain ⟨a, b, e⟩ := q.2.2 x m
    obtain ⟨a', b', e'⟩ := p.2.2 _ a
    rw [← mulVec_mulVec]
    exact ⟨a', b' ∘ b, by rw [mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩⟩
theorem CoreArithmeticNs4008.mvpoly_poly_eq_lem : CoreArithmeticNs4008 O U V ρ 1 1 := ⟨one_mem O.toSubring.matrix, one_mem O.toSubring.matrix, fun x m => by simp [m]⟩
end
def IsMatrixLinearLePred76 (d : Loc L ι c₀ O β U) : Loc L ι c₀ O β U :=
  { d with
    Γ := { carrier := {γ | CoreArithmeticNs4008 O U (d.𝔰 ⊔ d.𝔢) d.ρ γ.1.1 γ.2.1 ∧ CoreArithmeticNs4008 O U (d.𝔰 ⊔ d.𝔢) d.ρ γ⁻¹.1.1 γ⁻¹.2.1}
           mul_mem' := fun p q => ⟨p.1.mul q.1, q.2.mul p.2⟩
           one_mem' := ⟨CoreArithmeticNs4008.mvpoly_poly_eq_lem, CoreArithmeticNs4008.mvpoly_poly_eq_lem⟩
           inv_mem' := fun p => ⟨p.2, p.1⟩ }
    grp := fun _ h => h.1 }
theorem matrix_linear_le_lem_2224 {d : Loc L ι c₀ O β U} (s : d.MatrixLinearNs1724) : (IsMatrixLinearLePred76 d).MatrixLinearNs1724 := fun Γ _ a b ⟨π, h_eq_hyp_8246, e⟩ x p q =>
  have l : d.Γ ≤ (IsMatrixLinearLePred76 d).Γ := fun γ m => ⟨d.grp γ m, d.grp _ (inv_mem m)⟩
  Submodule.span_mono (Set.image_mono inf_le_left) (s (Γ ⊓ d.Γ) inf_le_right
    ((Subgroup.inf_relIndex_right _ _).trans_ne fun z => a (Subgroup.relIndex_eq_zero_of_le_right l z))
    ((Subgroup.inf_relIndex_right _ _).trans_le ((Subgroup.relIndex_le_of_le_right l a).trans b))
    ⟨π, h_eq_hyp_8246, fun γ m u => ⟨e γ (l m) u, m⟩⟩ x p q)
theorem prime_iff_lem_32 (d : Loc L ι c₀ O β U) : MatrixLinearNs2226 (IsMatrixLinearLePred76 d) ↔ IsMatrixExistsPred178 O U (d.𝔰 ⊔ d.𝔢) d.ρ β := by
  have k : ∀ γ : (IsMatrixLinearLePred76 d).Γ, MatrixLinearNs1586 O U (d.𝔰 ⊔ d.𝔢) d.ρ γ.1.2.1 γ⁻¹.1.2.1 := fun γ => ⟨γ.1.2.mul_inv, _, _, γ.1.1.mul_inv, γ.2⟩
  have k' : ∀ h h', MatrixLinearNs1586 O U (d.𝔰 ⊔ d.𝔢) d.ρ h h' → ∃ γ : (IsMatrixLinearLePred76 d).Γ, γ.1.2.1 = h ∧ γ⁻¹.1.2.1 = h' := fun h h' ⟨e, g, g', e', p⟩ =>
    ⟨⟨(⟨g, g', e', mul_eq_one_comm.1 e'⟩, ⟨h, h', e, mul_eq_one_comm.1 e⟩), p⟩, rfl, rfl⟩
  refine ⟨fun s c h E i e u u' p a => ?_, fun s c h E i e g a => s c h E i e _ _ (fun j => k (g j)) fun u u' p => ?_⟩
  · choose g g1 g2 using fun j => k' _ _ (p j)
    obtain rfl := funext g1
    obtain rfl := funext g2
    exact s c h E i e g fun γ => a _ _ (k γ)
  · obtain ⟨γ, rfl, rfl⟩ := k' _ _ p
    exact a γ
def tensorKronecker (A : CoreArithmeticNs1920 n K) : CoreArithmeticNs3798 n K := LinearMap.ker A.mulVecLin
theorem surj_eq_lem_2 : Function.Surjective (tensorKronecker : CoreArithmeticNs1920 n K → _) := fun V => by
  obtain ⟨f, h⟩ := LinearMap.exists_extend (LinearMap.id (R := K) (M := V))
  refine ⟨LinearMap.toMatrix' (LinearMap.id - V.subtype ∘ₗ f), Submodule.ext fun x => ?_⟩
  rw [tensorKronecker, LinearMap.mem_ker, mulVecLin_apply, LinearMap.toMatrix'_mulVec]
  exact sub_eq_zero.trans ⟨fun e => Set.mem_of_eq_of_mem e (f x).2, fun m => (congrArg Subtype.val (LinearMap.congr_fun h ⟨x, m⟩)).symm⟩
variable (L c₀ O β y U) in
def ConvexMeasureGenNs (Z 𝔢 𝔰 𝔱 : CoreArithmeticNs3798 n K) (e : Fin n → CoreArithmeticNs1920 n K) (ρ : IsPolynomialRingsEqPred490 n K →ₗ[K] Matrix ι ι K) (f : Fin n → IsPolynomialRingsEqPred490 n K) : Prop :=
  (MatrixLinearNs2734 L 𝔢 ∧ MatrixLinearNs2734 L U ∧ MatrixLinearNs2734 L 𝔰 ∧ ∀ x ∈ 𝔰, x ∈ 𝔢 ⊔ U) ∧ ((∀ a ∈ Z, ConvexMeasureCellNs6 L a (Z ⊔ 𝔢 ⊔ U)) ∧ ∀ a ∈ 𝔢, ConvexMeasureCellNs6 L a U) ∧
  ((∀ i, f i ∈ Z ∧ ∀ χ, ∃ m : Finset.Icc (-c₀ : ℤ) c₀, ad L K (f i) * e χ = (m.1 : K) • e χ) ∧
    ∀ x ∈ Z, ∃ a : Fin n → K, ∑ i, a i • f i = x) ∧ (∀ a, ConvexMeasureCellNs6 L a (Z ⊔ 𝔢 ⊔ 𝔰) → ConvexMeasureCellNs6 L a U) ∧
  (((∀ χ, e χ * e χ = e χ) ∧ (∀ χ ψ, χ ≠ ψ → e χ * e ψ = 0) ∧ ∑ χ, e χ = 1) ∧ (∀ χ, IsMatrixMemPred10 O (β • e χ)) ∧ (∀ x ∈ 𝔱, x ∈ 𝔰) ∧
    (∀ x ∈ 𝔰, ConvexMeasureCellNs6 L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ Z, ∃ a : Fin n → K, ∑ i, a i • e i = ad L K s) ∧ (β ∈ O ∧ CoreArithmeticNs466 L O β 𝔢) ∧
  ((∀ x ∈ U, ∀ z ∈ U, ρ x = ρ z → x = z) ∧ ∀ x ∈ U, (∀ x' ∈ U, ρ (matrix_linear_le_of_matrix_lem_2 L K x x') = ρ x * ρ x' - ρ x' * ρ x) ∧
    (ArtinGaloisNs846 O x → IsMatrixMemPred10 O (β • ρ x)) ∧ ((∀ a ∈ U, IsMatrixMemPred10 O (ρ a) → (ρ x * ρ a).trace ∈ O) → IsMatrixMemPred10 O (β • ρ x))) ∧
  IsMatrixExistsPred178 O U (𝔰 ⊔ 𝔢) ρ β ∧ ∃ x ∈ U, (∀ a ∈ U, ArtinGaloisNs846 O a → x ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ a ∈ O) ∧ ∃ i, y = x i
variable (L ι c₀ O) in
def ArtinGaloisNs2456 (p : K × K) : Prop := ∃ (u z e s t : CoreArithmeticNs1920 n K) (ε : Fin n → CoreArithmeticNs1920 n K) (r : Fin n → Matrix ι ι K) (f : Fin n → IsPolynomialRingsEqPred490 n K),
  ConvexMeasureGenNs c₀ L O p.1 p.2 (tensorKronecker u) (tensorKronecker z) (tensorKronecker e) (tensorKronecker s) (tensorKronecker t) ε (Fintype.linearCombination K r) f
variable (L ι c₀ O) in
def MatrixLinearNs1182 (p : K × K) : Prop := ∃ (U : CoreArithmeticNs3798 n K) (d : Loc L ι c₀ O p.1 U), MatrixLinearNs2226 (IsMatrixLinearLePred76 d) ∧
  ∃ x ∈ U, (∀ a ∈ U, ArtinGaloisNs846 O a → x ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ a ∈ O) ∧ ∃ i, p.2 = x i
open Polynomial in
theorem IsIntegralExistsPred {A E : CoreArithmeticNs1920 n K} {t : K} (h : A * E = t • E) (p : ℤ[X]) : aeval A p * E = aeval t p • E := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, ← Algebra.smul_def, algebraMap_smul]
  | add p q a b => rw [map_add, map_add, add_mul, add_smul, a, b]
  | monomial k a b => rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X, mul_assoc, h, mul_smul_comm, b,
      smul_smul, mul_comm]
theorem poly_prod_iff_lem [CharZero K] {p : K × K} : ArtinGaloisNs2456 c₀ L ι O p ↔ MatrixLinearNs1182 c₀ L ι O p := by
  have pr : ∀ t : K, Polynomial.aeval t (∏ i ∈ Finset.Icc (-c₀ : ℤ) c₀, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0 ↔
      ∃ m : Finset.Icc (-c₀ : ℤ) c₀, t = m.1 := fun t => by simp [Finset.prod_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨u, z, e, s, t, ε, r, f, a1, a2, ⟨a3, h_le_hyp_9558⟩, polynomial_rings_le_lem_1128, ⟨polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, artin_galois_le_lem_2288⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩
    refine ⟨_, ⟨tensorKronecker z, tensorKronecker e, tensorKronecker s, ε, _, ⊥, ⟨⟨matrix_linear_eq_lem_9404 a1.1, matrix_linear_eq_lem_9404 a1.2.1, matrix_linear_eq_lem_9404 a1.2.2.1, a1.2.2.2⟩, a2, fun x m => ?_, polynomial_rings_le_lem_1128⟩,
      ⟨⟨⟨polynomial_rings_le_lem_1056.1, polynomial_rings_le_lem_1056.2.1⟩, polynomial_rings_le_lem_1056.2.2⟩, polynomial_rings_exists_lem_148, _, a7, core_arithmetic_le_lem_6554, fun x m => (Submodule.mem_span_range_iff_exists_fun K).2 (artin_galois_le_lem_2288 x m)⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406,
      fun γ m => Subgroup.mem_bot.1 m ▸ CoreArithmeticNs4008.mvpoly_poly_eq_lem⟩, (prime_iff_lem_32 _).2 polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩
    obtain ⟨a, rfl⟩ := h_le_hyp_9558 x m
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a3 i).1, (mul_one _).symm.trans ?_⟩)
    rw [← polynomial_rings_le_lem_1056.2.2, Finset.mul_sum]
    exact Finset.sum_eq_zero fun χ _ => ((a3 i).2 χ).elim fun m h => by rw [IsIntegralExistsPred h, (pr _).2 ⟨m, rfl⟩, zero_smul]
  · rintro ⟨U, d, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩
    rw [prime_iff_lem_32] at polynomial_rings_eq_lem_3516
    obtain ⟨Z, E, S, ε, ρ, Γ, ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩, ⟨polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, T, a7, core_arithmetic_le_lem_6554, artin_galois_le_lem_2288⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, matrix_linear_eq_lem_4104⟩ := d
    obtain ⟨f, f1, f2⟩ := core_arithmetic_eq_lem_10100 (S := {z ∈ Z | MatrixLinearNs2588 c₀ (ad L K z)}) ⟨zero_mem _, by
      rw [MatrixLinearNs2588, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul]; simp [sum_eq_zero_lem_176]⟩
    obtain ⟨r, rfl⟩ : ∃ r, Fintype.linearCombination K r = ρ := ⟨fun i => ρ (Pi.single i 1), LinearMap.ext fun x => by
      simp only [Fintype.linearCombination_apply, ← map_smul, ← map_sum, ← pi_eq_sum_univ']⟩
    obtain ⟨u, rfl⟩ := surj_eq_lem_2 U
    obtain ⟨z, rfl⟩ := surj_eq_lem_2 Z
    obtain ⟨e, rfl⟩ := surj_eq_lem_2 E
    obtain ⟨s, rfl⟩ := surj_eq_lem_2 S
    obtain ⟨t, rfl⟩ := surj_eq_lem_2 T
    have h_submodule_eq_hyp_10 := fun x m => (Submodule.mem_span_range_iff_exists_fun K).1 (artin_galois_le_lem_2288 x m)
    refine ⟨u, z, e, s, t, ε, r, f, ⟨abs_lt_lem_292 a1.1, abs_lt_lem_292 a1.2.1, abs_lt_lem_292 a1.2.2.1, a1.2.2.2⟩, a2, ⟨fun i => ⟨(f1 i).1, fun χ => ?_⟩,
      fun x m => f2 x (a3 m)⟩, polynomial_rings_le_lem_1128, ⟨⟨polynomial_rings_le_lem_1056.idem, polynomial_rings_le_lem_1056.ortho, polynomial_rings_le_lem_1056.complete⟩, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, h_submodule_eq_hyp_10⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩
    obtain ⟨a, h⟩ := h_submodule_eq_hyp_10 _ (Submodule.mem_sup_right (f1 i).1)
    have k : ad L K (f i) * ε χ = a χ • ε χ := by
      rw [← h, Finset.sum_mul, Finset.sum_eq_single χ (fun ψ _ o => by rw [smul_mul_assoc, polynomial_rings_le_lem_1056.ortho o, smul_zero]) (by simp),
        smul_mul_assoc, (polynomial_rings_le_lem_1056.idem χ).eq]
    obtain o | o := smul_eq_zero.1 ((IsIntegralExistsPred k _).symm.trans ((congrArg (· * ε χ) (f1 i).2).trans (zero_mul _)))
    · obtain ⟨m, o⟩ := (pr _).1 o
      exact ⟨m, by rw [k, o]⟩
    · exact ⟨⟨0, by simp⟩, by rw [o, mul_zero, smul_zero]⟩
theorem MatrixLinearNs1182.tensor_liouville_prop_lem_2 {u u' : K} (a : u ∈ O) (b : u' ∈ O) : MatrixLinearNs1182 c₀ L ι O (β, y) → MatrixLinearNs1182 c₀ L ι O (u * β, u' * y) :=
  fun ⟨U, d, s, x, m, h, i, e⟩ => ⟨U, up d a, s.up a, u' • x, U.smul_mem _ m, fun z p q => smul_dotProduct u' x _ ▸ mul_mem b (h z p q),
    i, congrArg (u' * ·) e⟩

end PureShimuraBounds.CoreArithmeticNs2858
