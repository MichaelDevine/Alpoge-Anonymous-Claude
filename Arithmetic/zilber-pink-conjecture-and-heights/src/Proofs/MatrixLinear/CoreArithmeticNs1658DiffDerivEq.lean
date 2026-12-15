import Proofs.SchemesCurves.MatrixLinearNs2568IdealEqZero
import Proofs.PolynomialRings.CoreArithmeticNs1658MatrixLinearRing
import Proofs.MatrixLinear.PMatrixEq466

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.CoreArithmeticNs1658
open Matrix MvPolynomial PureShimura.CoreArithmeticNs3762 PureShimura.MatrixLinearNs2048 PureShimura.MatrixLinearNs2048.P
variable {A A' B Q R R' S S' ι Ω Ω' : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing Q] [CommRing R] [CommRing R'] [CommRing S]
  [CommRing S'] {n N : ℕ}

def diff_deriv_eq_lem (φ : R →+* A) (d : MatrixLinearRingNs4 R) : R →+ A := .mk' (fun a => φ (d a)) fun a b => by rw [map_add, map_add]
theorem matrix_linear_eq_lem_5180 (φ : R →+* A) (d : MatrixLinearRingNs4 R) : MatrixLinearNs380 φ (diff_deriv_eq_lem φ d) := fun a b => by simp [diff_deriv_eq_lem, mul_comm]
def supp_coeff_eq_lem_16 (φ : R →+* A) (d : MatrixLinearRingNs4 A) : R →+ A := .mk' (fun a => d (φ a)) fun a b => by rw [map_add, map_add]
theorem matrix_linear_exists_lem_972 (φ : R →+* A) (d : MatrixLinearRingNs4 A) : MatrixLinearNs380 φ (supp_coeff_eq_lem_16 φ d) := fun a b => by simp [supp_coeff_eq_lem_16, mul_comm]
section
variable (schemes_curves_exists_lem_148 : SchemesCurvesStruct94)
include schemes_curves_exists_lem_148
theorem matrix_linear_eq_lem_9848 (ψ : S →+* R) (ψ' : S →+* R') (τ : Ω → R) (τ' : Ω → R') : ∃ (Q : Type) (_ : CommRing Q) (η : R →+* Q) (η' : R' →+* Q),
    η.comp ψ = η'.comp ψ' ∧ (∀ o, η (τ o) = η' (τ' o)) ∧ η.range ⊔ η'.range = ⊤ ∧ (∀ (A : Type) [CommRing A] (ξ : R →+* A) (val_fld_48 : R' →+* A),
      ξ.comp ψ = val_fld_48.comp ψ' → (∀ o, ξ (τ o) = val_fld_48 (τ' o)) → ∃ ζ : Q →+* A, ζ.comp η = ξ ∧ ζ.comp η' = val_fld_48) ∧ ∀ δ δ', MatrixLinearNs380 η δ → MatrixLinearNs380 η' δ' →
      (∀ a, δ (ψ a) = δ' (ψ' a)) → (∀ o, δ (τ o) = δ' (τ' o)) → ∃ d : MatrixLinearRingNs4 Q, (∀ a, d (η a) = δ a) ∧ ∀ a, d (η' a) = δ' a := by
  obtain ⟨Q, _, η, η', e, g, -, -, u, d⟩ := schemes_curves_exists_lem_148 _ R R' (eval₂Hom ψ τ) (eval₂Hom ψ' τ')
  have x : ∀ o, η (τ o) = η' (τ' o) := fun o => by simpa using RingHom.congr_fun e (X o)
  refine ⟨Q, _, η, η', RingHom.ext fun a => by simpa using RingHom.congr_fun e (C a), x, g, fun A _ ξ val_fld_48 a b => u A ξ val_fld_48
    (ringHom_ext (fun r => by simpa using RingHom.congr_fun a r) fun o => by simpa using b o), fun δ δ' l l' a b => d δ δ' l l' fun f => ?_⟩
  induction f using MvPolynomial.induction_on with
  | C r => simpa using a r
  | add f g h k => simp only [map_add, h, k]
  | mul_X f o h => rw [map_mul (eval₂Hom ψ τ), map_mul (eval₂Hom ψ' τ'), l, l', h, eval₂Hom_X', eval₂Hom_X', b, x, show η _ = η' _ from RingHom.congr_fun e f]
theorem MatrixLinearStruct180 (ψ : S →+* R) (μ : S →+* B) (ψ' : S' →+* R') (μ' : S' →+* B) (τ : Ω → R) (σ : Ω → B) (τ' : Ω' → R') (σ' : Ω' → B) :
    ∃ (Q : Type) (_ : CommRing Q) (η : R →+* Q) (β : B →+* Q) (η' : R' →+* Q), η.comp ψ = β.comp μ ∧ η'.comp ψ' = β.comp μ' ∧
      (∀ o, η (τ o) = β (σ o)) ∧ (∀ o, η' (τ' o) = β (σ' o)) ∧ η.range ⊔ β.range ⊔ η'.range = ⊤ ∧
      (∀ (ξ : R →+* ℂ) (z : B →+* ℂ) (val_fld_48 : R' →+* ℂ), ξ.comp ψ = z.comp μ → val_fld_48.comp ψ' = z.comp μ' → (∀ o, ξ (τ o) = z (σ o)) →
        (∀ o, val_fld_48 (τ' o) = z (σ' o)) → ∃ ζ : Q →+* ℂ, ζ.comp η = ξ ∧ ζ.comp β = z ∧ ζ.comp η' = val_fld_48) ∧
      ∀ (d : MatrixLinearRingNs4 R) (D : MatrixLinearRingNs4 B) δ', MatrixLinearNs380 η' δ' → (∀ a, δ' (ψ' a) = β (D (μ' a))) →
        (∀ o, d (τ o) = 0 ∧ D (σ o) = 0) → (∀ o, δ' (τ' o) = 0 ∧ D (σ' o) = 0) →
          (∀ a, ∃ b, d (ψ a) = ψ b ∧ D (μ a) = μ b) → ∃ e : MatrixLinearRingNs4 Q, (∀ a, e (η a) = η (d a)) ∧ (∀ a, e (β a) = β (D a)) ∧ ∀ a, e (η' a) = δ' a := by
  obtain ⟨Q₁, _, η, β, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := matrix_linear_eq_lem_9848 schemes_curves_exists_lem_148 ψ μ τ σ
  obtain ⟨Q, _, θ, η', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := matrix_linear_eq_lem_9848 schemes_curves_exists_lem_148 (β.comp μ') ψ' (β ∘ σ') τ'
  refine ⟨Q, _, θ.comp η, θ.comp β, η', congrArg θ.comp a1, mvpoly_poly_eq_lem_1986.symm, fun o => congrArg θ (a2 o), fun o => (polynomial_rings_eq_lem_4406 o).symm, ?_,
    fun ξ z val_fld_48 c c' t t' => ?_, fun d D δ' l c' t t' c => ?_⟩
  · rw [← RingHom.map_range, ← RingHom.map_range, ← Subring.map_sup, a3, ← RingHom.range_eq_map, polynomial_rings_eq_lem_3516]
  · obtain ⟨ζ, rfl, rfl⟩ := polynomial_rings_le_lem_1128 _ ξ z c t
    obtain ⟨ζ, rfl, rfl⟩ := polynomial_rings_exists_lem_690 _ ζ val_fld_48 c'.symm fun o => (t' o).symm
    exact ⟨ζ, rfl, rfl, rfl⟩
  obtain ⟨e, u, v⟩ := polynomial_rings_le_lem_1056 _ _ (matrix_linear_eq_lem_5180 η d) (matrix_linear_eq_lem_5180 β D) (fun a => let ⟨b, x, y⟩ := c a
    (congrArg η x).trans ((RingHom.congr_fun a1 b).trans (congrArg β y).symm)) fun o => by simp [diff_deriv_eq_lem, t o]
  obtain ⟨e', u', v'⟩ := core_arithmetic_le_lem_4402 _ δ' (matrix_linear_eq_lem_5180 θ e) l (fun a => (congrArg θ (v _)).trans (c' a).symm) fun o => by simp [diff_deriv_eq_lem, v, t' o]
  exact ⟨e', fun a => (u' _).trans (congrArg θ (u a)), fun a => (u' _).trans (congrArg θ (v a)), v'⟩
theorem matrix_linear_prop_lem_1848 {F : Type} [Field F] {t : Fin n → R} (h : MatrixLinearNs2828 t) (w : R →+* F) (k : Subfield F) (m : ∀ i, w (t i) ∈ k) (r : R) :
    IsIntegral k (w r) := by
  obtain ⟨Q, _, η, η', -, -, e, -, u, -⟩ := schemes_curves_exists_lem_148 _ k R (eval₂Hom (Int.castRingHom k) fun i => ⟨_, m i⟩) (eval₂Hom (Int.castRingHom R) t)
  obtain ⟨ζ, a, rfl⟩ := u F k.subtype w (ringHom_ext' (RingHom.ext_int _ _) fun i => by simp)
  obtain ⟨P, b, c⟩ := polynomial_rings_exists_lem_480 (e h) (η' r)
  exact ⟨P, b, by rw [show algebraMap k F = _ from a.symm, RingHom.comp_apply, ← Polynomial.hom_eval₂, c, map_zero]⟩
end

variable {P : MatrixLinearNs1610 A N n} {P' : MatrixLinearNs1610 A' N n} {φ : A →+* B} {φ' : A' →+* B} {D : Fin n → MatrixLinearRingNs4 B} {c : CoreArithmeticNs1920 N B}
theorem sum_eq_lem_2530 (β : B →+* R) (x : IsPolynomialRingsEqPred490 N B) : (P.ad φ x).map β = P.ad (β.comp φ) (β ∘ x) := matrix_eq_lem_374 β _ x
theorem matrix_sum_eq_zero_lem_4 (β : B →+* R) (d : MatrixLinearRingNs4 B) : (P.convex_measure_le_lem_46 φ d).map β = ∑ j, β (d (φ (P.t j))) • (P.Γ j).map (β.comp φ) := by
  ext a b; simp [MatrixLinearNs1610.convex_measure_le_lem_46, Matrix.sum_apply]
theorem matrix_linear_prop_lem_2522 {pr : ι → B →+* R} (inj : ∀ b, (∀ i, pr i b = 0) → b = 0) {D' : Fin n → MatrixLinearRingNs4 R} (h : ∀ i l b, pr i (D l b) = D' l (pr i b))
    (u : IsUnit c) (m : ∀ i, P.ArtinGaloisNs82 ((pr i).comp φ) P' ((pr i).comp φ') D' (c.map (pr i))) : P.ArtinGaloisNs82 φ P' φ' D c := by
  have e : ∀ {a b : B}, (∀ i, pr i a = pr i b) → a = b := fun k => sub_eq_zero.1 (inj _ fun i => by rw [map_sub, k, sub_self])
  have e' : ∀ {κ κ' : Type} {a b : Matrix κ κ' B}, (∀ i, a.map (pr i) = b.map (pr i)) → a = b := fun k =>
    Matrix.ext fun a b => e fun i => congrFun₂ (k i) a b
  refine ⟨fun l => ⟨fun a => e fun i => (h i l _).trans (((m i).ext l).1 a), fun a => e fun i => ?_⟩, ⟨u, fun x => e' fun i => ?_⟩,
    funext fun a => e fun i => congrFun (f := pr i ∘ _) (g := pr i ∘ _) ?_ a, fun l => e' fun i => ?_, e' fun i => ?_⟩
  · simpa only [map_sum, map_mul, h, RingHom.comp_apply] using ((m i).ext l).2 a
  · rw [Matrix.map_mul, Matrix.map_mul, sum_eq_lem_2530, sum_eq_lem_2530, sum_eq_lem_322]; exact (m i).lie.2 _
  · have : pr i ∘ (c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = c.map (pr i) *ᵥ ((pr i).comp φ ∘ P.h) - (pr i).comp φ' ∘ P'.h :=
      funext fun a => (map_sub _ _ _).trans (congrArg (· - _) (congrFun (sum_eq_lem_322 _ _ _) a))
    rw [sum_eq_lem_322, sum_eq_lem_2530, this]; exact (m i).convexMeasureDef_370
  · rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, matrix_sum_eq_zero_lem_4]
    simp only [h]
    exact (congrArg (· + _) (Matrix.ext fun a b => h i l _)).trans ((m i).flat l)
  · rw [Matrix.map_mul, Matrix.map_mul]
    exact (m i).jac.trans (congrArg (· * _) (Matrix.ext fun a b => (h i b _).symm))
theorem matrix_linear_mem_lem_2070 (ok : P.ConvexMeasureSitesNs2) (u : IsUnit (2 : A)) (m : P.ArtinGaloisNs82 φ P' φ' D c) {T : Subring B} (h : ∀ a, φ a ∈ T) (h' : ∀ a, φ' a ∈ T)
    (k : ∀ a b, c a b ∈ T) (l : Fin n) : (∀ b, D l (φ' (P'.t b)) ∈ T) ∧ ∀ a b, D l (c a b) ∈ T := by
  obtain ⟨r, e⟩ := MatrixLinearNs2568.artin_galois_eq_zero_lem_558 ok u
  have j : ∀ b, D l (φ' (P'.t b)) ∈ T := fun b => by
    have := polynomial_rings_mem_of_matrix_lem_6 (polynomial_rings_mem_of_matrix_lem_6 (c := P'.l.map φ') (fun _ _ => h' _) k) (c' := r.map φ) (fun _ _ => h _) b l
    rwa [m.jac, Matrix.mul_assoc, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at this
  refine ⟨j, fun a b => (congrArg (· ∈ T) (congrFun₂ (eq_sub_of_add_eq (m.flat l)) a b)).mpr <| sub_mem (polynomial_rings_mem_of_matrix_lem_6 (fun a b => ?_) k a b)
    (polynomial_rings_mem_of_matrix_lem_6 k (fun _ _ => h _) a b)⟩
  rw [MatrixLinearNs1610.convex_measure_le_lem_46, Matrix.sum_apply]
  exact sum_mem fun i _ => mul_mem (j i) (h' _)
theorem sum_eq_lem_2078 {s : WittSubspaceNs8} [Fintype ι] {P : MatrixLinearNs1610 A s.N n} {g : CoreArithmeticNs1920 s.N B} {d : ι → MatrixLinearRingNs4 B} {a : ι → IsPolynomialRingsEqPred490 s.N B} (h : ∀ l, ArtinGaloisNs2926 P φ g (d l) (a l))
    {η : B →+* Q} {δ : MatrixLinearRingNs4 Q} {c : ι → Q} (k : ∀ f, δ (η f) = ∑ l, c l * η (d l f)) :
    ArtinGaloisNs2926 P (η.comp φ) (g.map η) δ (∑ l, c l • fun r => η (a l r)) := by
  refine ⟨fun x => ?_, ?_⟩
  · simp only [RingHom.comp_apply, k, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [(h l).1 x]; simp only [map_sum, map_mul, Finset.mul_sum, mul_assoc]
  have e : P.convex_measure_le_lem_46 (η.comp φ) δ = ∑ l, c l • (P.convex_measure_le_lem_46 φ (d l)).map η := by
    simp only [matrix_sum_eq_zero_lem_4, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [MatrixLinearNs1610.convex_measure_le_lem_46, RingHom.comp_apply, k, Finset.sum_smul]
  rw [e, show (g.map η).map δ = ∑ l, c l • (g.map (d l)).map η from Matrix.ext fun i j => by simp [k, Matrix.sum_apply], L.sum_mem_lem_2116,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [L.matrix_linear_eq_zero_lem_1314, mul_smul_comm, smul_mul_assoc, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add η), (h l).2, Matrix.map_mul, matrix_sum_eq_lem_132]
  rfl
theorem matrix_det_eq_lem_296 {s : WittSubspaceNs8} (h : CoreArithmeticNs1252 s A) (φ : A →+* B) : CoreArithmeticNs1252 s B := ⟨map_ofNat φ 2 ▸ h.1.map φ, by
  rw [show matrix_linear_mem_lem_2370 s.L B = φ.mapMatrix (matrix_linear_mem_lem_2370 s.L A) from Matrix.ext fun _ _ => (map_intCast φ _).symm, ← φ.map_det]; exact h.2.map φ⟩
theorem matrix_det_exists_lem_10 (u : IsUnit c) (β : B →+* R) : c⁻¹.map β = (c.map β)⁻¹ := (inv_eq_left_inv (by
  rw [← Matrix.map_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det c).1 u), Matrix.map_one _ (map_zero β) (map_one β)])).symm
theorem finrank_submodule_matrix_eq_lem {m : ℕ} {E : Matrix (Fin N) (Fin m) ℂ} (h : E.rank = N) : ∃ X : Matrix (Fin m) (Fin N) ℂ, E * X = 1 :=
  mulVec_surjective_iff_exists_right_inverse.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (h.trans (Module.finrank_fin_fun ℂ).symm)))
theorem matrix_linear_eq_lem_44 {s : WittSubspaceNs8} {T : Subring Q} {c : CoreArithmeticNs1920 s.N T} {c' : CoreArithmeticNs1920 s.N Q} {q : ℕ} (e : c.map T.subtype = (q : Q) • c') :
    (CoreArithmeticNs3732 c' → IsMatrixEqPred52 s 1 c' → CoreArithmeticNs3732 c ∧ IsMatrixEqPred52 s (q : T) c) ∧ ∀ (d : MatrixLinearRingNs4 T) (d' : MatrixLinearRingNs4 Q) a a', (∀ b, (d b).1 = d' b) →
      c'.map d' + c' * ad s.L Q (T.subtype ∘ a) = ad s.L Q (T.subtype ∘ a') * c' → c.map d + c * ad s.L T a = ad s.L T a' * c := by
  refine ⟨fun f l => ⟨fun a b h => Subtype.ext ((congrFun₂ e a b).trans (by rw [Matrix.smul_apply, f a b h, smul_zero]; rfl)),
    fun x => Matrix.map_injective T.subtype_injective ?_⟩, fun d d' a a' h k => Matrix.map_injective T.subtype_injective ?_⟩ <;> beta_reduce
  · rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_mul, Matrix.map_mul, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, sum_eq_lem_322, e, map_natCast, smul_mulVec, L.matrix_linear_eq_zero_lem_1314,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← l, one_smul]
  rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, e, smul_mul_assoc, mul_smul_comm, ← k, smul_add]
  exact congrArg (· + _) (Matrix.ext fun i j => (h _).trans ((congrArg d' (congrFun₂ e i j)).trans (by simp)))

end PureShimura.PolynomialRingsNs526.CoreArithmeticNs1658
