import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.PolynomialRings.MWittSubspaceNs304Part2
import Proofs.MatrixLinear.PolynomialRingsNs568MvpolyPolyCoeff
import Proofs.PolynomialRings.PolynomialRingsNs568PolynomialRingsEq
set_option autoImplicit false

namespace MatrixLinearNs2554.PolynomialRingsNs1678
end MatrixLinearNs2554.PolynomialRingsNs1678
namespace CoreArithmeticNs1970.PolynomialRingsNs1678
open MatrixLinearNs2554 MatrixLinearNs2554.PolynomialRingsNs1678
variable [MatrixLinearNs16]
open MvPolynomial CoreArithmeticNs1970.M PolynomialRingsNs1172
open PolynomialRingsNs1172.C (matrixLinearDef_1116 IsArtinGaloisEqPred256 PolynomialRingsNs1004 CoreArithmeticNs226)
open PolynomialRingsNs1172.C.PolynomialRingsNs568 (mvpoly_poly_coeff_ne_zero_lem polynomial_rings_prop_lem_664)
open Fintype (card)
attribute [local irreducible] PolynomialRingsNs1172.absDef_436
variable {α γ τ τ' : Type} {B a j k κ : ℕ} {p q : C.ArtinGaloisNs1316 α τ}

theorem polynomialRingsDef_1188 {Ω : Type} [Field Ω] (x : τ → Ω) (P : MvPolynomial τ Ω) : bind₁ (fun t => (C (x t) : MvPolynomial Empty Ω)) P = C (eval x P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]
theorem mvpoly_poly_tot_deg_le_lem_236 (h : CoreArithmeticNs226 a p) (w : τ → α) : IsArtinGaloisEqPred256 (a * (1 + 2)) fun Ω _ c => eval (c ∘ w) (p Ω c) = 0 :=
  polynomial_rings_prop_lem_664.iff (fun Ω _ c => by rw [polynomialRingsDef_1188, C_eq_zero]; rfl) (polynomial_rings_prop_lem_664.zero (mvpoly_poly_coeff_ne_zero_lem.bind h fun t => mvpoly_poly_coeff_ne_zero_lem.par (τ := Empty) (w t)))
theorem deriv_norm_integral_le_lem_2 (h : CoreArithmeticNs226 a p) (w : τ → α) : IsArtinGaloisEqPred256 (a * (1 + 2) + card Empty + 2) fun Ω _ c => eval (c ∘ w) (p Ω c) ≠ 0 :=
  polynomial_rings_prop_lem_664.iff (fun Ω _ c => by simp only [polynomialRingsDef_1188, eval_C, exists_const]; rfl) (polynomial_rings_prop_lem_664.ne (mvpoly_poly_coeff_ne_zero_lem.bind h fun t => mvpoly_poly_coeff_ne_zero_lem.par (τ := Empty) (w t)))
theorem sum_mem_of_ideal_lem_10 {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ R : MvPolynomial (Fin κ) Ω} (h : ¬ ∃ w, eval w χ = 0 ∧ eval w R ≠ 0) :
    R ∈ (Ideal.span {χ}).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω), mem_vanishingIdeal_iff]
  exact fun x m => by_contra fun n => h ⟨x, m χ (Ideal.mem_span_singleton_self χ), n⟩
theorem val_iff_lem_160 {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ R : MvPolynomial (Fin κ) Ω} (i : Irreducible χ) :
    χ ∣ R ↔ ¬ ∃ w, eval w χ = 0 ∧ eval w R ≠ 0 :=
  ⟨fun ⟨s, e⟩ ⟨w, u, v⟩ => v (by rw [e, map_mul, u, zero_mul]), fun h => Ideal.mem_span_singleton.1
    (((Ideal.span_singleton_prime i.ne_zero).2 i.prime).radical ▸ sum_mem_of_ideal_lem_10 h)⟩
theorem nu_2 {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ : MvPolynomial (Fin κ) Ω} : ¬ IsUnit χ ↔ ∃ w, eval w χ = 0 :=
  ⟨fun n => by_contra fun h => n (Ideal.span_singleton_eq_top.1 (Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2
    (sum_mem_of_ideal_lem_10 fun ⟨w, u, _⟩ => h ⟨w, u⟩)))), fun ⟨w, u⟩ h => (h.map (eval w)).ne_zero u⟩

def Q (a : ℕ) (p : C.ArtinGaloisNs1316 α τ) : Prop := ∀ (γ : Type) (ι : α → γ), CoreArithmeticNs226 a fun Ω _ c => p Ω (c ∘ ι)
theorem IsConvexMeasureExistsPred2 [Fintype τ] (l : card τ + 2 ≤ a) (h : Q a p) (h' : Q a q) :
    IsArtinGaloisEqPred256 (20 * a) fun Ω _ c => ∃ w, eval w (p Ω c) = 0 ∧ eval w (q Ω c) ≠ 0 :=
  have := polynomial_rings_prop_lem_664.ex (polynomial_rings_prop_lem_664.and (mvpoly_poly_tot_deg_le_lem_236 (h (α ⊕ τ) .inl) .inr) (deriv_norm_integral_le_lem_2 (h' (α ⊕ τ) .inl) .inr))
  polynomial_rings_prop_lem_664.mono (by simp only [Fintype.card_empty]; omega) (polynomial_rings_prop_lem_664.iff (fun _ _ _ => exists_congr fun _ => Iff.rfl) this)
theorem computable_abs_exists_lem [Fintype τ] [Fintype γ] {r : C.ArtinGaloisNs1316 γ τ} (l : card τ + 2 ≤ a) (l' : card γ ≤ a) (h : Q a p) (U : Q a r) :
    IsArtinGaloisEqPred256 (20 * a) fun Ω _ c => ∃ u v, p Ω c = r Ω u * r Ω v ∧ (∃ w, eval w (r Ω u) = 0) ∧ ∃ w, eval w (r Ω v) = 0 :=
  have U := U (α ⊕ (γ ⊕ γ) ⊕ τ ⊕ τ)
  have := polynomial_rings_prop_lem_664.ex (polynomial_rings_prop_lem_664.and (polynomial_rings_prop_lem_664.zero (mvpoly_poly_coeff_ne_zero_lem.sub (mvpoly_poly_coeff_ne_zero_lem.mono (a.le_add_left a) (h _ .inl)) (mvpoly_poly_coeff_ne_zero_lem.mul (U fun i => .inr (.inl (.inl i)))
    (U fun i => .inr (.inl (.inr i)))))) (polynomial_rings_prop_lem_664.and (mvpoly_poly_tot_deg_le_lem_236 (U fun i => .inr (.inl (.inl i))) fun i => .inr (.inr (.inl i)))
    (mvpoly_poly_tot_deg_le_lem_236 (U fun i => .inr (.inl (.inr i))) fun i => .inr (.inr (.inr i)))))
  polynomial_rings_prop_lem_664.mono (by simp only [Fintype.card_sum]; omega) (polynomial_rings_prop_lem_664.iff (fun _ _ _ => ⟨fun ⟨_, e, x, y⟩ => ⟨_, _, sub_eq_zero.1 e, ⟨_, x⟩, _, y⟩,
    fun ⟨u, v, e, ⟨w, x⟩, w', y⟩ => ⟨Sum.elim (Sum.elim u v) (Sum.elim w w'), sub_eq_zero.2 e, x, y⟩⟩) this)
def G (B k : ℕ) (p : C.ArtinGaloisNs1316 α τ) : Prop := 4 ≤ B → Q (B ^ k) p
theorem tensorPower (h : 4 ≤ B) (j k : ℕ) : B ^ j + B ^ k + 2 ≤ B ^ (j + k + 1) ∧ B ^ j * (B ^ k + 2) ≤ B ^ (j + k + 1) := by
  have u := Nat.one_le_pow j B (by omega)
  have v := Nat.one_le_pow k B (by omega)
  have w := Nat.mul_le_mul_left (B ^ j * B ^ k) h
  rw [pow_succ, pow_add]
  exact ⟨by nlinarith, by nlinarith⟩
theorem up (h : G B j p) (l : j ≤ k := by decide) : G B k p := fun b γ ι => mvpoly_poly_coeff_ne_zero_lem.mono (Nat.pow_le_pow_right (by omega) l) (h b γ ι)
theorem polynomialRingsDef_42 (t : τ) : G (α := α) B 0 fun _ _ _ => X t := fun _ _ _ => mvpoly_poly_coeff_ne_zero_lem.var t
theorem matrix_linear_eq_of_matrix_lem_4 (i : α) : G (τ := τ) B 0 fun _ _ c => C (c i) := fun _ _ ι => mvpoly_poly_coeff_ne_zero_lem.par (ι i)
theorem mvpoly_poly_eq_lem : G (α := α) (τ := τ) B 0 fun _ _ _ => 1 := fun _ _ _ => mvpoly_poly_coeff_ne_zero_lem.mono zero_le_one mvpoly_poly_coeff_ne_zero_lem.one
theorem mul (h : G B j p) (h' : G B k q) : G B (j + k + 1) fun Ω _ c => p Ω c * q Ω c := fun b γ ι =>
  mvpoly_poly_coeff_ne_zero_lem.mono (le_trans (by omega) (tensorPower b j k).1) (mvpoly_poly_coeff_ne_zero_lem.mul (h b γ ι) (h' b γ ι))
theorem core_arithmetic_prop_lem_12 (h : G B j p) (h' : G B k q) : G B (j + k + 1) fun Ω _ c => p Ω c - q Ω c := fun b γ ι =>
  mvpoly_poly_coeff_ne_zero_lem.mono (le_trans (by omega) (tensorPower b j k).1) (mvpoly_poly_coeff_ne_zero_lem.sub (mvpoly_poly_coeff_ne_zero_lem.mono (Nat.le_add_right _ (B ^ k)) (h b γ ι)) (mvpoly_poly_coeff_ne_zero_lem.mono (Nat.le_add_left _ _) (h' b γ ι)))
theorem core_arithmetic_prop_lem_8 {r : Fin a → C.ArtinGaloisNs1316 α τ} (l : a ≤ B) (h : ∀ i, G B k (r i)) : G B (k + 1 + 1) fun Ω _ c => ∑ i, r i Ω c := fun b γ ι =>
  mvpoly_poly_coeff_ne_zero_lem.mono (le_trans (by rw [Fintype.card_fin, pow_one]; omega) (tensorPower b k 1).1) (mvpoly_poly_coeff_ne_zero_lem.sum fun i => h i b γ ι)
theorem polynomial_rings_eq_lem_4 {r : τ → C.ArtinGaloisNs1316 α τ'} (h : G B j p) (h' : ∀ t, G B k (r t)) :
    G B (j + k + 1) fun Ω _ c => bind₁ (fun t => r t Ω c) (p Ω c) := fun b γ ι => mvpoly_poly_coeff_ne_zero_lem.mono (tensorPower b j k).2 (mvpoly_poly_coeff_ne_zero_lem.bind (h b γ ι) fun t => h' t b γ ι)
theorem polynomial_rings_iff_lem_218 {N e : ℕ} (l : (e + 2) ^ (N + 2) ≤ B) (i : WittSubspaceNs304 N e → α) : G B 1 fun _ _ c => matrixLinearDef_1116 (c ∘ i) := fun _ _ ι =>
  mvpoly_poly_coeff_ne_zero_lem.mono (l.trans (pow_one B).ge) (mvpoly_poly_coeff_ne_zero_lem.matrixLinearDef_1116 (ι ∘ i))
theorem polynomial_rings_eq_lem_5192 {p : C.ArtinGaloisNs1316 α (Fin (κ + 1 + 1))} (h : G B k p) : G B (k + 0 + 1) fun Ω _ c => polynomialRingsDef_188 (p Ω c) :=
  polynomial_rings_eq_lem_4 (k := 0) (r := fun t Ω _ _ => (Fin.cons 1 X : Fin (κ + 1 + 1) → MvPolynomial (Fin (κ + 1)) Ω) t) h (Fin.cases mvpoly_poly_eq_lem fun t => polynomialRingsDef_42 t)
theorem polynomial_rings_eq_lem_4856 {M δ : ℕ} (σ : PolynomialRingsNs1658 M κ δ) (l : M + 1 ≤ B) {p : C.ArtinGaloisNs1316 (Fin σ.s) (Fin (κ + 1 + 1))} (h : G B k p) :
    G B (k + 3 + 1) fun Ω _ c => σ.π c (p Ω c) :=
  polynomial_rings_eq_lem_4 (r := fun t Ω _ c => (Fin.cons (X (σ.e 0)) (Fin.cons (∑ i, C (c (σ.n i)) * X i) fun j => X (σ.e j.succ)) :
    Fin (κ + 1 + 1) → MvPolynomial (Fin (M + 1)) Ω) t) h
    (Fin.cases (up (polynomialRingsDef_42 _)) (Fin.cases (core_arithmetic_prop_lem_8 l fun i => mul (matrix_linear_eq_of_matrix_lem_4 (σ.n i)) (polynomialRingsDef_42 i)) fun _ => up (polynomialRingsDef_42 _)))

theorem polynomial_rings_le_lem_1006 (artin_galois_eq_lem_6736 : PolynomialRingsStruct412) (fr : MvpolyPolyCoeffStruct60) : IsPolynomialRingsEqPred780 := by
  intro M κ δ σ K F _ _ _ _ _ _ g β b le ty hy
  have km : κ + 1 ≤ M + 1 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding σ.e
  unfold PolynomialRingsNs1658.Le at le
  have sz : ∀ e N, e ≤ g → N ≤ g + 1 → (e + 2) ^ (N + 2) ≤ T 2 g := fun e N u v =>
    tensorLiouvilleDef_134 2 0 ((Le.coreArithmeticDef_56 (le_trans (by omega) (core_arithmetic_le_lem_5336 0 _))).pow (Le.coreArithmeticDef_56 (le_trans (by omega) (core_arithmetic_le_lem_5336 0 _))))
  have tr : ∀ {a} {P : PolynomialRingsNs1004 (Fin σ.s)}, IsArtinGaloisEqPred256 a P → a ≤ 20 * T 2 g ^ 59 → (P K β ↔ P F b) := fun d l =>
    artin_galois_eq_lem_6736 _ K F _ β b _ ⟨ty.1, fun R r => have e := core_arithmetic_le_lem_6424 (j := 8) (l.trans (tensorLiouvilleDef_134 (n := 11) 3 2 ((Le.abelian_heights_le_lem_14 (a := 20)).mul ((Le.coreArithmeticDef_56 le_rfl).pow Le.abelian_heights_le_lem_14))))
      ty.2 R ⟨r.1.trans e, r.2.trans (Nat.pow_le_pow_right two_pos e)⟩⟩ d
  have matrix_linear_eq_of_cont_lem_18 : g + 65536 ≤ T 2 g := core_arithmetic_le_lem_5336 2 _
  generalize T 2 g = B at sz tr matrix_linear_eq_of_cont_lem_18
  have ArtinGaloisNs1758 : 4 ≤ B := by omega
  have Z : B ≤ B ^ 59 := Nat.le_self_pow (by omega) B
  have cf : card (Fin (κ + 1)) + 2 ≤ B ^ 59 := le_trans (by rw [Fintype.card_fin]; clear Z; omega) Z
  have matrix_linear_ne_zero_lem_38 : B ^ 59 ≤ 20 * B ^ 59 := Nat.le_mul_of_pos_left _ (by decide)
  have sd := sz σ.d (κ + 1) (by omega) (by omega)
  have H := polynomial_rings_iff_lem_218 sd σ.h
  have A := fun i => polynomial_rings_iff_lem_218 sd (σ.a i)
  have Φ := fun i => polynomial_rings_iff_lem_218 (sz δ M (by omega) (by omega)) (σ.f i)
  have χ := up (k := 59) (polynomial_rings_eq_lem_5192 H) (by decide) ArtinGaloisNs1758
  have nd : ∀ {R : C.ArtinGaloisNs1316 (Fin σ.s) (Fin (κ + 1))}, G B 59 R → ((∃ w, eval w (polynomialRingsDef_188 (σ.H β)) = 0 ∧ eval w (R K β) ≠ 0) ↔
      ∃ w, eval w (polynomialRingsDef_188 (σ.H b)) = 0 ∧ eval w (R F b) ≠ 0) := fun h =>
    have := tr (IsConvexMeasureExistsPred2 cf χ (h ArtinGaloisNs1758)) le_rfl; this
  have complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : Irreducible (polynomialRingsDef_188 (σ.H β)) := by
    have z := mt (tr (polynomial_rings_prop_lem_664.zero (χ _ id)) matrix_linear_ne_zero_lem_38).1 hy.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.ne_zero
    refine ⟨nu_2.2 (((nd (up mvpoly_poly_eq_lem)).2 ((nu_2.1 hy.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.1).imp fun w h => ⟨h, by simp⟩)).imp fun w h => h.1), fun u v e => by_contra fun n => ?_⟩
    have dg := ((fr K κ σ.d).2.2.2 (β ∘ σ.h)).1
    obtain ⟨u, rfl⟩ := (fr K κ σ.d).2.2.1 u ((totalDegree_le_of_dvd_of_isDomain ⟨v, e⟩ z).trans dg)
    obtain ⟨v, rfl⟩ := (fr K κ σ.d).2.2.1 v ((totalDegree_le_of_dvd_of_isDomain ⟨_, e.trans (mul_comm _ _)⟩ z).trans dg)
    have c : (σ.d + 1) ^ (κ + 1 + 1) ≤ B := ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans sd
    obtain ⟨x, y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := (tr (computable_abs_exists_lem cf (le_trans (by simpa only [Fintype.card_fun, Fintype.card_fin] using c) Z) χ
      (up (k := 59) (polynomial_rings_eq_lem_5192 (polynomial_rings_iff_lem_218 sd id)) (by decide) ArtinGaloisNs1758)) le_rfl).1 ⟨u, v, e, nu_2.1 (not_or.1 n).1, nu_2.1 (not_or.1 n).2⟩
    exact (hy.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.isUnit_or_isUnit core_arithmetic_le_lem_1694).elim (nu_2.2 y2) (nu_2.2 h_val_hyp_172)
  have mvpoly_poly_det_exists_lem_2 : ∀ {R : C.ArtinGaloisNs1316 (Fin σ.s) (Fin (κ + 1))}, G B 59 R → (polynomialRingsDef_188 (σ.H β) ∣ R K β ↔ polynomialRingsDef_188 (σ.H b) ∣ R F b) := fun h =>
    (val_iff_lem_160 complex_analytic_eq_zero_of_mvpoly_poly_lem_12).trans ((not_congr (nd h)).trans (val_iff_lem_160 hy.complex_analytic_eq_zero_of_mvpoly_poly_lem_12).symm)
  have polynomial_rings_mem_lem_312 : ∀ {R : C.ArtinGaloisNs1316 (Fin σ.s) (Fin (M + 1))}, G B 50 R → (σ.IsSumExistsPred2 β (R K β) ↔ σ.IsSumExistsPred2 b (R F b)) := fun h =>
    mvpoly_poly_det_exists_lem_2 (up (polynomial_rings_eq_lem_4 h fun i => polynomial_rings_eq_lem_5192 (A i)))
  have π := fun i => polynomial_rings_eq_lem_4856 σ (by omega) (A i)
  have o : β (σ.h σ.μ) = 1 := by
    simpa [sub_eq_zero, hy.one] using tr (mvpoly_poly_tot_deg_le_lem_236 (τ := Empty) (mvpoly_poly_coeff_ne_zero_lem.sub (mvpoly_poly_coeff_ne_zero_lem.par (σ.h σ.μ)) (mvpoly_poly_coeff_ne_zero_lem.mono zero_le_one mvpoly_poly_coeff_ne_zero_lem.one)) Empty.elim)
      (le_trans (le_trans (by decide) ((Nat.le_add_left 65536 g).trans matrix_linear_eq_of_cont_lem_18)) (Z.trans matrix_linear_ne_zero_lem_38))
  have tensorLiouvilleDef_130 : ∀ i : Fin (M + 1), G (α := Fin σ.s) B 1 fun _ _ _ => X i ^ (σ.t + δ) := fun i _ _ _ =>
    mvpoly_poly_coeff_ne_zero_lem.mono (by rw [pow_one]; omega) (mvpoly_poly_coeff_ne_zero_lem.pow _ (mvpoly_poly_coeff_ne_zero_lem.var i))
  exact ⟨o, complex_analytic_eq_zero_of_mvpoly_poly_lem_12, mt (polynomial_rings_mem_lem_312 (up (polynomialRingsDef_42 _))).1 hy.del, fun j => (mvpoly_poly_det_exists_lem_2 (up (core_arithmetic_prop_lem_12 (polynomial_rings_eq_lem_5192 (A _)) (mul (polynomial_rings_eq_lem_5192 (A _)) (polynomialRingsDef_42 _))))).2 (hy.mvpolyPolySuppDef_10 j),
    (polynomial_rings_mem_lem_312 (up (polynomial_rings_eq_lem_4 (polynomial_rings_eq_lem_4856 σ (by omega) H) Φ))).2 hy.on, fun i => (polynomial_rings_mem_lem_312 (up (polynomial_rings_eq_lem_4 (core_arithmetic_prop_lem_12 (mul (π i) (polynomialRingsDef_42 _)) (mul (π _) (polynomialRingsDef_42 i))) Φ))).2 (hy.eq i),
    mt (polynomial_rings_mem_lem_312 (up (polynomial_rings_eq_lem_4 (mul (polynomialRingsDef_42 _) (π _)) Φ))).1 hy.off, fun i => (polynomial_rings_mem_lem_312 (up (core_arithmetic_prop_lem_12 (tensorLiouvilleDef_130 i) (core_arithmetic_prop_lem_8 (by omega) fun l =>
      mul (polynomial_rings_iff_lem_218 (sz σ.t M (by omega) (by omega)) (σ.c i l)) (Φ l))))).2 (hy.matrix_linear_eq_lem_3490 i)⟩

end CoreArithmeticNs1970.PolynomialRingsNs1678
