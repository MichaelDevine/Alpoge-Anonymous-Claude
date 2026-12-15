import Proofs.AbelianHeights.ArtinGaloisNs2890LogHeightFinrank
import Proofs.MatrixLinear.XCoreArithmeticNs2062
import Proofs.ArtinGalois.KComplexAnalytic

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.T
open ArtinGaloisNs2890.K
open PolynomialRingsNs (ArtinGaloisStruct462)
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (ArtinGaloisStruct14 K N)}

def PolynomialRingsNs1260 (φ : ℕ → ℕ) : Prop := ∃ c, ∀ e, 2 ≤ e → φ e ≤ e ^ c
namespace PolynomialRingsNs1260
variable {φ ψ : ℕ → ℕ}
theorem const (a : ℕ) : PolynomialRingsNs1260 fun _ => a := ⟨a, fun _ h => (Nat.lt_pow_self h).le⟩
theorem polynomial_rings_eq_lem_6 : PolynomialRingsNs1260 fun e => e := ⟨1, fun _ _ => (pow_one _).ge⟩
theorem mul : PolynomialRingsNs1260 φ → PolynomialRingsNs1260 ψ → PolynomialRingsNs1260 fun e => φ e * ψ e := fun ⟨a, h⟩ ⟨b, h'⟩ =>
  ⟨a + b, fun e c => pow_add e a b ▸ Nat.mul_le_mul (h e c) (h' e c)⟩
theorem pow (n : ℕ) : PolynomialRingsNs1260 φ → PolynomialRingsNs1260 fun e => φ e ^ n := fun ⟨a, h⟩ =>
  ⟨a * n, fun e c => pow_mul e a n ▸ Nat.pow_le_pow_left (h e c) n⟩
theorem add : PolynomialRingsNs1260 φ → PolynomialRingsNs1260 ψ → PolynomialRingsNs1260 fun e => φ e + ψ e := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b + 1, fun e c => by
  have := (h e c).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (h' e c).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (e ^ (a + b)) c
  rw [pow_succ]; beta_reduce; omega⟩
end PolynomialRingsNs1260

def artinGaloisDef_1592 (x : ArtinGaloisStruct14 K N) : Fin N → K := fun l => x l.succ / x 0
theorem artin_galois_eq_lem_1442 {x : ArtinGaloisStruct14 K N} (h : x 0 ≠ 0) : artinGaloisDef_8 (artinGaloisDef_1592 x) = (x 0)⁻¹ • x :=
  funext (Fin.cases (inv_mul_cancel₀ h).symm fun _ => div_eq_inv_mul _ _)
theorem artin_galois_eq_lem_9362 (s : K →+* L) (a : Fin N → K) : artinGaloisDef_8 (s ∘ a) = s ∘ artinGaloisDef_8 a := funext (Fin.cases (map_one s).symm fun _ => rfl)
theorem artin_galois_ne_zero_lem_830 (s : K →+* L) (x : ArtinGaloisStruct14 K N) : artinGaloisDef_1592 (s ∘ x) = s ∘ artinGaloisDef_1592 x := funext fun _ => (map_div₀ s _ _).symm
theorem artin_galois_ne_zero_lem_98 {c : K} (h : c ≠ 0) (x : ArtinGaloisStruct14 K N) : artinGaloisDef_1592 (c • x) = artinGaloisDef_1592 x := funext fun _ => mul_div_mul_left _ _ h
theorem mvpoly_poly_tot_deg_exists_lem_32 (a : Fin N → K) : artinGaloisDef_8 a ≠ 0 := fun z => one_ne_zero (congrFun z 0)
theorem artin_galois_ne_zero_of_mvpoly_poly_lem_20 [CharZero K] {A : MvPolynomial (Fin N) K} (h : A.totalDegree ≤ m) : ∃ G : MatrixLinearNs70 K N, G.IsHomogeneous m ∧
    (A ≠ 0 → G ≠ 0) ∧ ∀ x, x 0 ≠ 0 → eval x G = x 0 ^ m * eval (artinGaloisDef_1592 x) A := by
  have u : (∑ i ∈ Finset.range (A.totalDegree + 1), MvPolynomial.X 0 ^ (m - i) * rename Fin.succ (homogeneousComponent i A) :
      MatrixLinearNs70 K N).IsHomogeneous m := IsHomogeneous.sum _ _ _ fun i a => by
    have := (isHomogeneous_X_pow (R := K) (0 : Fin (N + 1)) (m - i)).mul
      ((homogeneousComponent_isHomogeneous i A).rename_isHomogeneous (f := Fin.succ))
    rwa [Nat.sub_add_cancel ((Nat.le_of_lt_succ (Finset.mem_range.1 a)).trans h)] at this
  generalize hG : (∑ i ∈ _, _ : MatrixLinearNs70 K N) = G at u
  have v : ∀ a, eval (artinGaloisDef_8 a) G = eval a A := fun a => by
    conv_rhs => rw [← sum_homogeneousComponent A]
    rw [← hG, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, eval_X, eval_rename]
    exact (congrArg (· * _) (one_pow _)).trans (one_mul _)
  exact ⟨G, u, fun n z => n (MvPolynomial.funext fun a => by rw [← v, z, map_zero, map_zero]), fun x n => by
    rw [← v, ← matrix_linear_eq_lem_136 u, artin_galois_eq_lem_1442 n, smul_inv_smul₀ n]⟩
theorem artin_galois_ne_zero_lem_350 (s : K →+* L) {H : MatrixLinearNs70 L N} (h : H.IsHomogeneous m) (n : H ≠ 0) : MatrixLinearNs2764 m X fun x => eval (s ∘ x) H ≠ 0 := by
  obtain ⟨μ, hμ⟩ := ne_zero_iff.1 n
  obtain ⟨φ, Φ, a, -, b⟩ := mvpoly_poly_coeff_exists_lem_48 (σ := Fin (N + 1)) s hμ
  exact ⟨Φ H, m, ne_zero_iff.2 ⟨μ, (b H).1 μ ▸ a⟩, (b H).2.1 m h, le_rfl, fun x _ z w => z (by rw [(b H).2.2, w, map_zero])⟩
theorem mvpoly_poly_tot_deg_ne_zero_lem_6 : MatrixLinearNs2764 1 X fun x => x 0 ≠ 0 :=
  ⟨_, 1, X_ne_zero 0, isHomogeneous_X _ _, le_rfl, fun _ _ z => by simpa using z⟩
theorem artin_galois_ne_zero_of_mvpoly_poly_lem_12 [CharZero L] (s : K →+* L) {A : MvPolynomial (Fin N) L} (h : A.totalDegree ≤ m) (n : A ≠ 0) :
    MatrixLinearNs2764 m X fun x => x 0 ≠ 0 → eval (s ∘ artinGaloisDef_1592 x) A ≠ 0 :=
  let ⟨_, a, b, c⟩ := artin_galois_ne_zero_of_mvpoly_poly_lem_20 h
  (artin_galois_ne_zero_lem_350 s a (b n)).mono le_rfl subset_rfl fun x _ z w =>
    artin_galois_ne_zero_lem_830 s x ▸ right_ne_zero_of_mul (c (s ∘ x) ((map_ne_zero s).2 w) ▸ z)
section
variable {σ : K →+* ArtinGaloisStruct462} {f : ArtinGaloisNs82 K N e} {g : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N}
theorem artin_galois_exists_lem_154 (σ : K →+* ArtinGaloisStruct462) (f : ArtinGaloisNs82 K N e) (h : 0 < e) : ∃ g, Lift σ f g :=
  ⟨⟨(f.map σ).F, e, h, (f.map σ).hom, fun _ a => by_contra fun n => (f.map σ).polynomial_rings_ne_zero_lem_482 n (funext a)⟩, rfl, fun _ => rfl⟩
theorem artin_galois_eq_lem_814 (h : Lift σ f g) (x : ArtinGaloisStruct14 K N) : g.matrix_linear_exists_lem_20 (σ ∘ x) = σ ∘ f.arithmeticAction x :=
  funext fun i => (congrArg _ (h.2 i)).trans (matrix_linear_iff_of_mvpoly_poly_lem_4 σ _ x)
theorem artin_galois_eq_lem_2850 (h : Lift σ f g) (a : Fin N → K) : den g (σ ∘ a) = σ (f.arithmeticAction (artinGaloisDef_8 a) 0) := by
  rw [den, artin_galois_eq_lem_9362, artin_galois_eq_lem_814 h]; rfl
theorem artin_galois_eq_lem_8452 (h : Lift σ f g) (a : Fin N → K) : arithmeticAction g (σ ∘ a) = σ ∘ artinGaloisDef_1592 (f.arithmeticAction (artinGaloisDef_8 a)) := by
  rw [← artin_galois_ne_zero_lem_830, ← artin_galois_eq_lem_814 h, ← artin_galois_eq_lem_9362]; rfl
theorem artin_galois_eq_lem_7730 {s : K →+* L} {j : L →+* ArtinGaloisStruct462} (h : Lift (j.comp s) f g) : Lift j (f.map s) g :=
  ⟨h.1, fun i => (h.2 i).trans (map_map _ _ _).symm⟩
end
variable [NumberField K]
theorem artin_galois_ne_zero_lem_154 (H : PolynomialRingsStruct318) (σ : K →+* ArtinGaloisStruct462) (a : Fin N → K) : computable_eq_lem_34 (σ ∘ a) = ht (artinGaloisDef_8 a) := by rw [computable_eq_lem_34, artin_galois_eq_lem_9362, H.1, ht]
theorem artin_galois_eq_lem_10100 (H : PolynomialRingsStruct318) (σ : K →+* ArtinGaloisStruct462) {x : ArtinGaloisStruct14 K N} (h : x 0 ≠ 0) : computable_eq_lem_34 (σ ∘ artinGaloisDef_1592 x) = ht x := by
  rw [artin_galois_ne_zero_lem_154 H, artin_galois_eq_lem_1442 h]; exact log_height_eq_lem_22 _ (inv_ne_zero h)
def polynomial_rings_eq_lem_3886 (σ : K →+* ArtinGaloisStruct462) : IntermediateField ℚ ArtinGaloisStruct462 := σ.toRatAlgHom.fieldRange
theorem finrank_inj_eq_lem (σ : K →+* ArtinGaloisStruct462) : finrank ℚ (polynomial_rings_eq_lem_3886 σ) = finrank ℚ K :=
  (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finrank_eq.symm
theorem finrank_exists_lem_18 (σ : K →+* ArtinGaloisStruct462) : FiniteDimensional ℚ (polynomial_rings_eq_lem_3886 σ) :=
  Module.finite_of_finrank_pos (finrank_inj_eq_lem σ ▸ Module.finrank_pos)
theorem ArtinGaloisStruct26 {ι : Type} [Fintype ι] (σ : K →+* ArtinGaloisStruct462) (a : ι → ArtinGaloisStruct462) : ∃ (L : Type) (_ : Field L) (_ : NumberField L)
    (j : L →+* ArtinGaloisStruct462) (s : K →+* L) (x : ι → L), j.comp s = σ ∧ j ∘ x = a :=
  have := finrank_exists_lem_18 σ
  ⟨↥(polynomial_rings_eq_lem_3886 σ ⊔ IntermediateField.adjoin ℚ (Set.range a)), inferInstance, NumberField.of_module_finite ℚ _, algebraMap _ _,
    σ.codRestrict _ fun t => (le_sup_left : polynomial_rings_eq_lem_3886 σ ≤ _) ⟨t, rfl⟩,
    fun i => ⟨a i, (le_sup_right : _ ≤ polynomial_rings_eq_lem_3886 σ ⊔ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩, rfl, rfl⟩

theorem artin_galois_eq_lem_6500 (H : PolynomialRingsStruct318) : IsArtinGaloisExistsPred38 := by
  intro N
  have p : PolynomialRingsNs1260 fun e => ArtinGaloisNs2890.X.coreArithmeticDef_2492 N e + e := ((PolynomialRingsNs1260.const _).mul (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.mul ((PolynomialRingsNs1260.const _).mul (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow N)))).add PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  obtain ⟨c, hc⟩ := (PolynomialRingsNs1260.const 2).mul (p.add ((PolynomialRingsNs1260.const 4).mul
    (((PolynomialRingsNs1260.const ((N + 1) ^ 2)).mul ((p.add (PolynomialRingsNs1260.const 1)).pow (N + 1))).pow 2)))
  refine ⟨c, fun K _ _ e f X Y U e2 PolynomialRingsNs994 h a b mvpolyPolySuppDef_90 σ g mvpoly_poly_le_of_submodule_lem z z0 => ?_⟩
  replace hc : 2 * (ArtinGaloisNs2890.X.coreArithmeticDef_2492 N e + e + IsAbelianHeightsLePred24 N (ArtinGaloisNs2890.X.coreArithmeticDef_2492 N e + e)) ≤ e ^ c := hc e e2
  obtain ⟨L, _, _, j, s, z, rfl, rfl⟩ := ArtinGaloisStruct26 σ z
  replace mvpoly_poly_le_of_submodule_lem := artin_galois_eq_lem_7730 mvpoly_poly_le_of_submodule_lem
  rw [artin_galois_eq_lem_2850 mvpoly_poly_le_of_submodule_lem, map_ne_zero] at z0
  rw [artin_galois_eq_lem_8452 mvpoly_poly_le_of_submodule_lem, artin_galois_eq_lem_10100 H _ z0, artin_galois_ne_zero_lem_154 H]
  refine (abelian_heights_le_of_mvpoly_poly_lem_10 (m := ArtinGaloisNs2890.X.coreArithmeticDef_2492 N e) (fun i => by
      obtain ⟨A, -, w⟩ := ArtinGaloisNs2890.X.matrixCoeffSumDef (f.map s) (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (h.map s)
    ((matrix_lt_lem_104 s).2 (mvpolyPolySuppDef_90.mono (by omega) subset_rfl)) (a.map s) (b.map s) (mvpoly_poly_tot_deg_exists_lem_32 z)).trans (add_le_add_right ?_ _)
  have : (2 * IsAbelianHeightsLePred24 N (ArtinGaloisNs2890.X.coreArithmeticDef_2492 N e + e) : ℝ) ≤ e ^ c := by exact_mod_cast le_trans (by omega) hc
  nlinarith [Nat.cast_nonneg (α := ℝ) (IsAbelianHeightsLePred24 N (ArtinGaloisNs2890.X.coreArithmeticDef_2492 N e + e))]

end ArtinGaloisNs2890.T
