import Proofs.MatrixLinear.KCoreArithmeticNs2824
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.K
open MvPolynomial PolynomialRingsNs274 P
variable {R d i j k l : ℕ} {s : Sc} {K α σ : Type} [Field K] [MatrixLinearNs44 K α]
theorem core_arithmetic_exists_lem_22 (x : ℕ) : 9 * x ≤ ack 5 x := by
  have := @Nat.lt_two_pow_self x
  refine le_trans ?_ ((ack_succ_right_le_ack_succ_left 3 _).trans (ack_succ_right_le_ack_succ_left 4 x))
  rw [ack_three, add_assoc, add_assoc, pow_add]; omega
def witt_subspace_le_lem_560 (b : ContainsSpecialLinear R) : Sc := ⟨(ack 5)^[2], R, (ack_mono_right 5).iterate 2,
  fun x b => ((sum_eq_lem_62 1 b).le x b).trans (ack_mono_right 5 (lt_ack_right 5 x).le), b⟩
instance {b : ContainsSpecialLinear R} : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) R 0 := ⟨le_rfl⟩
theorem polynomial_rings_le_lem_248 (b : ContainsSpecialLinear R) (j : ℕ) (h : j ≤ 9999 := by omega) : (witt_subspace_le_lem_560 b).convex_measure_le_lem_54 j ≤ A 1 R := by
  have e : ∀ r c, ack 6 (r + c) = (ack 5)^[c] (ack 6 r) := fun r c => by
    induction c with
    | zero => rfl
    | succ c t => rw [Function.iterate_succ_apply', ← t, ← add_assoc, ack_succ_succ]
  have : 65536 ≤ R := b
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 * j := ⟨R - 2 * j, by omega⟩
  exact ((congrFun (Function.iterate_mul _ 2 j) _).ge.trans ((ack_mono_right 5).iterate _
    ((show r + 2 * j ≤ 9 * r by omega).trans ((core_arithmetic_exists_lem_22 r).trans (ack_le_ack (by omega) le_rfl))))).trans_eq (e r _).symm
theorem polynomial_rings_le_lem_1562 [CharZero K] {T : CoreArithmeticNs1748 K} (ρ : ∀ w, PolynomialRingsNs1080.PolynomialRingsNs756 (T.r w)) (c : ∀ w w', PolynomialRingsNs1080.Core (T.r w) (T.r w')) (b : ContainsSpecialLinear R) : ArtinGaloisNs1484 T (witt_subspace_le_lem_560 b) :=
  ⟨fun _ β _ _ R o p q _ _ _ _ h => have : 65536 ≤ R := o
    PolynomialRingsNs1080.polynomial_rings_exists_lem_746 ρ c (by omega) p q (matrix_linear_eq_lem_4676 h ((PolynomialRingsNs1080.abs_le_lem_828 4 _ R).trans (ack_mono_right 5
      ((show R + (7 * diff_deriv_eq_lem K β + 14) ≤ 9 * R by omega).trans (core_arithmetic_exists_lem_22 R)))))⟩
instance {b : ContainsSpecialLinear R} : ArtinGaloisNs1484 artinGaloisDef_1422 (witt_subspace_le_lem_560 b) := polynomial_rings_le_lem_1562 (T := artinGaloisDef_1422) (fun _ => PolynomialRingsNs1080.core_arithmetic_eq_lem_17026) (fun _ _ => PolynomialRingsNs1080.core_arithmetic_le_lem_2446) b
instance {b : ContainsSpecialLinear R} : ArtinGaloisNs1484 IsArtinGaloisLePred46 (witt_subspace_le_lem_560 b) := polynomial_rings_le_lem_1562 (T := IsArtinGaloisLePred46) (fun _ => CoreArithmeticNs186.core_arithmetic_le_lem_4588) (fun _ _ => CoreArithmeticNs286.matrix_linear_prop_of_matrix_lem) b
instance {b : ContainsSpecialLinear R} : ArtinGaloisNs1484 IsMvpolyPolyValNePred (witt_subspace_le_lem_560 b) := polynomial_rings_le_lem_1562 (T := IsMvpolyPolyValNePred) (fun w : {O : ValuationSubring ℂ // O ≠ ⊤} => MatrixLinearNs1510.matrix_linear_iff_lem_120 (v := w.1.valuation))
  (fun w w' : {O : ValuationSubring ℂ // O ≠ ⊤} => MatrixLinearNs1510.matrix_linear_prop_of_matrix_lem (MatrixLinearNs1510.mvpoly_poly_eq_lem_1152 w.2) (MatrixLinearNs1510.mvpoly_poly_eq_lem_1152 w'.2)) b
theorem polynomial_rings_le_of_abs_lem_2 (b : ContainsSpecialLinear R) (n : ℕ) [h : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) n j] (l : j ≤ 9999 := by first | decide | omega) : n ≤ A 1 R := h.le.trans (polynomial_rings_le_lem_248 b j l)
theorem polynomial_rings_prop_of_abs_lem_6 (b : ContainsSpecialLinear R) {T : CoreArithmeticNs1748 K} {S : T.W → α → Prop} [h : CoreArithmeticNs2824 T (witt_subspace_le_lem_560 b) S j] (l : j ≤ 9999 := by first | decide | omega) :
    IsArtinGaloisEqPred256 T (A 1 R) S := matrix_linear_eq_lem_5486 h.h (polynomial_rings_le_lem_248 b j l)
theorem polynomial_rings_eq_lem_2100 {φ : α × K → K} (h : MatrixLinearNs2040 K R φ) {a : α} {z : K} (e : φ (a, z) = 0) (n : ∃ t, φ (a, t) ≠ 0) : ArtinGaloisNs2632 K R a z := fun _ =>
  (h ()).imp fun _ p => ⟨p.1, (p.2 _).symm.trans e, n.imp fun _ u v => u ((p.2 _).trans v)⟩

variable [Fintype σ] [DecidableEq σ]
abbrev CoreArithmeticNs2062 (σ : Type) (d : ℕ) := σ → Fin (d + 1)
def mvpolyPolyDef_182 (m : CoreArithmeticNs2062 σ d) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i
theorem mvpoly_poly_inj_eq_lem_14 : Function.Injective (mvpolyPolyDef_182 : CoreArithmeticNs2062 σ d → _) := fun _ _ h => funext fun i => Fin.ext (DFunLike.congr_fun h i)
def combinatorics_graph_eq_lem_5482 (c : CoreArithmeticNs2062 σ d → K) : MvPolynomial σ K := ∑ m, monomial (mvpolyPolyDef_182 m) (c m)
theorem coeff_sum_prod_eq_lem_2 (x : σ → K) (c : CoreArithmeticNs2062 σ d → K) : eval x (combinatorics_graph_eq_lem_5482 c) = ∑ m, c m * ∏ i, x i ^ (m i).1 := by
  simp [combinatorics_graph_eq_lem_5482, mvpolyPolyDef_182, eval_monomial, Finsupp.prod_fintype]
theorem coeff_eq_zero_lem_318 (c : CoreArithmeticNs2062 σ d → K) (m) : (combinatorics_graph_eq_lem_5482 c).coeff (mvpolyPolyDef_182 m) = c m := by simp [combinatorics_graph_eq_lem_5482, coeff_sum, coeff_monomial, mvpoly_poly_inj_eq_lem_14.eq_iff]
theorem mvpoly_poly_coeff_eq_zero_lem_10 (c : CoreArithmeticNs2062 σ d → K) {μ} (h : μ ∉ Set.range (mvpolyPolyDef_182 : CoreArithmeticNs2062 σ d → _)) : (combinatorics_graph_eq_lem_5482 c).coeff μ = 0 :=
  (coeff_sum _ _ _).trans (Finset.sum_eq_zero fun m _ => (coeff_monomial _ _ _).trans (if_neg fun e => h ⟨m, e⟩))
theorem mvpoly_poly_coeff_mem_lem_2 {P : MvPolynomial σ K} (h : P.totalDegree ≤ d) : combinatorics_graph_eq_lem_5482 (fun m : CoreArithmeticNs2062 σ d => P.coeff (mvpolyPolyDef_182 m)) = P := MvPolynomial.ext _ _ fun μ => by
  by_cases q : μ ∈ Set.range (mvpolyPolyDef_182 : CoreArithmeticNs2062 σ d → _)
  · obtain ⟨m, rfl⟩ := q; exact coeff_eq_zero_lem_318 _ m
  · exact (mvpoly_poly_coeff_eq_zero_lem_10 _ q).trans (by_contra fun n => q ⟨fun i => ⟨μ i, Nat.lt_succ_of_le ((monomial_le_degreeOf i (mem_support_iff.2
      (Ne.symm n))).trans ((degreeOf_le_totalDegree P i).trans h))⟩, Finsupp.ext fun _ => rfl⟩)
theorem card_tot_deg_le_lem (c : CoreArithmeticNs2062 σ d → K) : (combinatorics_graph_eq_lem_5482 c).totalDegree ≤ Fintype.card σ * d := totalDegree_finsetSum_le fun m _ =>
  (totalDegree_monomial_le _ _).trans ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le
    (Finset.sum_le_card_nsmul _ _ d fun i _ => Nat.le_of_lt_succ (m i).2))
theorem polynomial_rings_mem_of_card_lem_2 {c : CoreArithmeticNs2062 σ d → K} (h : ∀ m, PolynomialRingsNs410 R (c m)) (l : Fintype.card σ * d ≤ R) : PolynomialRingsNs8 R (combinatorics_graph_eq_lem_5482 c) := ⟨(card_tot_deg_le_lem c).trans l, fun μ => by
  by_cases q : μ ∈ Set.range (mvpolyPolyDef_182 : CoreArithmeticNs2062 σ d → _)
  · obtain ⟨m, rfl⟩ := q; exact (coeff_eq_zero_lem_318 c m).symm ▸ h m
  · exact (mvpoly_poly_coeff_eq_zero_lem_10 c q).symm ▸ polynomial_rings_le_lem_102 (abs_le_lem_52 (h 0))⟩
instance CoreArithmeticNs226.combinatorics_graph_eq_lem_5482 {f : α → σ → K} {g : α → CoreArithmeticNs2062 σ d → K} [h : PolynomialRingsNs782 K s f i] [h' : PolynomialRingsNs782 K s g j] [CoreArithmeticNs1070 s (Fintype.card σ) k] [CoreArithmeticNs1070 s d l] :
    CoreArithmeticNs226 K s (fun a => eval (f a) (combinatorics_graph_eq_lem_5482 (g a))) (max (max i j) (max k l) + 9) := by
  have := h.p; have := h'.p
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i := ⟨h.p.c⟩
  exact CoreArithmeticNs226.polynomial_rings_eq_lem_78 ⟨absDef s _ _, mvpoly_poly_coeff_ne_zero_lem s _⟩ fun a => coeff_sum_prod_eq_lem_2 _ _
theorem CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 {P : MvPolynomial σ K} (p : PolynomialRingsNs8 R P) [CoreArithmeticNs1070 s R j] [CoreArithmeticNs1070 s (Fintype.card σ) k] (α : Type) [MatrixLinearNs44 K α] (f : α → σ → K) (i : ℕ)
    [h : PolynomialRingsNs782 K s f i] : CoreArithmeticNs226 K s (fun a => eval (f a) P) (max i (max j k) + 9) := by
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i := ⟨h.p.c⟩
  have : LinearRecurrenceNs138 K s (fun m : CoreArithmeticNs2062 σ R => P.coeff (mvpolyPolyDef_182 m)) j := ⟨fun m => polynomial_rings_le_lem_1476 (p.2 _) (absDef s _ _)⟩
  have := CoreArithmeticNs226.combinatorics_graph_eq_lem_5482 (s := s) (f := f) (g := fun (_ : α) (m : CoreArithmeticNs2062 σ R) => P.coeff (mvpolyPolyDef_182 m)) (j := max i j) (h' := ⟨CoreArithmeticNs226.const⟩)
  exact this.up.polynomial_rings_eq_lem_78 fun a => by rw [mvpoly_poly_coeff_mem_lem_2 p.1]
theorem poly_nat_deg_eq_lem_22 (b : ContainsSpecialLinear R) (n : Fintype.card σ ≤ R) {P Q : MvPolynomial σ K} (p : PolynomialRingsNs8 R P) (q : PolynomialRingsNs8 R Q) {x : σ → K} {z : K}
    (u : eval x Q ≠ 0) (e : z * eval x Q = eval x P) : ArtinGaloisNs2632 K (A 1 R) x z := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card σ) 0 := ⟨n⟩
  have := CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 b) p
  have := CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 b) q
  exact polynomial_rings_eq_lem_2100 (φ := fun a : (σ → K) × K => a.2 * eval a.1 Q - eval a.1 P) (mono (mvpoly_poly_coeff_ne_zero_lem (witt_subspace_le_lem_560 b) 30) (polynomial_rings_le_lem_248 b 30)) (sub_eq_zero.2 e)
    ⟨z + 1, by rwa [← e, add_mul, one_mul, add_sub_cancel_left]⟩
theorem polynomial_rings_mem_of_mvpoly_poly_lem_78 (b : ContainsSpecialLinear R) (n : Fintype.card σ ≤ R) {q : Ideal (MvPolynomial σ ℂ)} (h : q = Ideal.span {f ∈ q | PolynomialRingsNs8 R f}) :
    IsArtinGaloisEqPred1512 (A 1 R) fun x : σ → ℂ => x ∈ zeroLocus ℂ q := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card σ) 0 := ⟨n⟩
  intro _ x _ y e m
  rw [h, zeroLocus_span]
  intro f t
  obtain ⟨P, p, u⟩ := mono (CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 b) t.2 _ id _).h (polynomial_rings_le_lem_248 b _ (by decide)) ()
  have := (e P 0 p (C_0 (σ := σ × Unit) (R := ℂ) ▸ mvpoly_poly_le_lem_318 (polynomial_rings_le_lem_102 (abs_le_lem_52 (p.2 0))))).1 (((u x).symm.trans (m f t.1)).trans (map_zero _).symm)
  exact (u y).trans (this.trans (map_zero _))
end PureShimuraBounds.K
