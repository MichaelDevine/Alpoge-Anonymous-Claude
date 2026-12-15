import Proofs.PolynomialRings.TensorLiouvilleNs172ArtinGalois56
import Proofs.MatrixLinear.KCoreArithmeticNs2824

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.M.TensorLiouvilleNs172
open MvPolynomial Set Function PureShimuraBounds.K
open scoped Classical
variable {k κ : Type} [Field k] [Algebra k ℂ] [Fintype κ] {C : (κ → ℂ) → (κ → ℂ) → Prop} {R d i : ℕ}

theorem matrix_linear_eq_of_matrix_lem_4 (S : Set (κ → ℂ)) (d : ℕ) : ∃ a : (κ → Fin (d + 1)) → (κ → Fin (d + 1)) → ℂ, ∀ w,
    w ∈ CoreArithmeticNs1670 k C S d ↔ C w w ∧ ∀ l, ∑ μ, a l μ * ∏ i, w i ^ (μ i : ℕ) = 0 := by
  let ν := fun (w : κ → ℂ) (μ : κ → Fin (d + 1)) => ∏ i, w i ^ (μ i : ℕ)
  obtain ⟨U, c⟩ := (Submodule.span ℂ (ν '' CoreArithmeticNs1670 k C S d)).exists_isCompl
  have e : ∀ v, (∀ l, ∑ μ, LinearMap.toMatrix' (U.projection _ c.symm) l μ * v μ = 0) ↔ v ∈ Submodule.span ℂ (ν '' CoreArithmeticNs1670 k C S d) := fun v => by
    rw [← Submodule.projection_apply_eq_zero_iff c.symm, ← LinearMap.toMatrix'_mulVec]
    exact funext_iff.symm
  refine ⟨_, fun w => ⟨fun h => ⟨h.1, (e _).2 (Submodule.subset_span ⟨w, h, rfl⟩)⟩, fun h => ⟨h.1, fun P l z => ?_⟩⟩⟩
  let f : ((κ → Fin (d + 1)) → ℂ) →ₗ[ℂ] ℂ := ∑ μ ∈ P.support, algebraMap k ℂ (P.coeff μ) • LinearMap.proj fun i => Fin.ofNat (d + 1) (μ i)
  have q : ∀ u, f (ν u) = aeval u P := fun u => by
    rw [aeval_def, eval₂_eq', LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun μ m => congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => congrArg (u i ^ ·) (Nat.mod_eq_of_lt
      (Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans ((degreeOf_le_totalDegree P i).trans l)))))
  exact (q w).symm.trans ((Submodule.span_le (p := LinearMap.ker f)).2 (by rintro _ ⟨u, t, rfl⟩; exact (q u).trans (t.2 P l z)) ((e _).1 h.2))
theorem inj_eq_lem_186 (i j R : ℕ) : A i (A j R) = A (i + j) R := (iterate_add_apply _ i j R).symm
theorem ideal_prime_card_le_lem_2 (j R : ℕ) : R ≤ A j R := id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
variable (polyIdealPrimeDef : CardStruct106) (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) (r : MatrixLinearNs510 k C)
include polyIdealPrimeDef matrixMatrixDef_114 r
theorem schemes_curves_eq_zero_of_diff_on_diff_lem (b : ContainsSpecialLinear R) (c : Fintype.card κ ≤ R) (g : IsArtinGaloisEqPred1512 R fun p : (κ → ℂ) × (κ → ℂ) => C p.1 p.2) (hd : d ≤ R) (hi : i ≤ R) (S : Set (κ → ℂ)) :
    (vanishingIdeal ℂ ((SchemesCurvesNs116 C)^[i] (CoreArithmeticNs1670 k C S d))).minimalPrimes.ncard ≤ A 34 R ∧
      ∀ q ∈ (vanishingIdeal ℂ ((SchemesCurvesNs116 C)^[i] (CoreArithmeticNs1670 k C S d))).minimalPrimes, q = Ideal.span {f ∈ q | f.totalDegree ≤ A 34 R} := by
  obtain ⟨a, e⟩ := matrix_linear_eq_of_matrix_lem_4 (k := k) (C := C) S d
  have := matrixMatrixDef_114.coreArithmeticDef_2880 b
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card κ) 0 := ⟨c⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) d 0 := ⟨hd⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) i 0 := ⟨hi⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) g).comp₂ (S := fun _ => C)
  have h := polyIdealPrimeDef ((κ → Fin (d + 1)) → (κ → Fin (d + 1)) → ℂ) κ _ (fun p => C p.2 p.2 ∧ ∀ t : Fin (i + 1) → κ → ℂ, t 0 = p.2 →
    (∀ j : Fin i, C (t j.castSucc) (t j.succ)) → C (t (Fin.last i)) (t (Fin.last i)) ∧
      ∀ l, ∑ μ, p.1 l μ * ∏ x, t (Fin.last i) x ^ (μ x : ℕ) = 0) a ((coreArithmeticDef_2880 b).abs_lt_lem_418 30) (absDef _ _ _) (absDef _ _ _) (polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 30)
  rw [← inj_eq_lem_186 4 30, Set.ext fun w => (tot_deg_exists_lem polynomial_rings_subset_lem_36.1 r i w).trans (show _ ↔ w ∈ {w | _} from and_congr_right' (forall₃_congr fun t _ _ => e _))]
  exact ⟨h.1, fun q u => (h.2 q (mem_insert_of_mem _ u)).1⟩
variable [Countable k] {B : ℕ → Set (κ → ℂ)} {O : Set (κ → ℂ)}
  (s : ∀ ρ, ∀ w ∈ B ρ, C w w ∧ (∃ b' : κ → k, w = algebraMap k ℂ ∘ b') ∧ ∀ y, C w y → y ∈ B (ρ + 1))
  (cn : ∀ Y : Set (κ → ℂ), (∀ y ∈ Y, ∀ y', C y y' → y' ∈ Y) → ∀ ρ, ∀ b ∈ B ρ, b ∈ Y → O ⊆ Y) (n : (B 0).Nonempty)
include s cn n
theorem convexMeasureDef_32 (m : ℕ) : ∀ R ρ, ContainsSpecialLinear R → Fintype.card κ ≤ R → (IsArtinGaloisEqPred1512 R fun p : (κ → ℂ) × (κ → ℂ) => C p.1 p.2) → m * (A 70)^[m] R ≤ ρ →
    (∀ w ∈ CoreArithmeticNs1670 k C (B ρ) R, artinGaloisDef_56 k w < m) → O ⊆ CoreArithmeticNs1670 k C (B ρ) R := by
  have mvpolyPolyDef_182 : Monotone B := monotone_nat_of_le_succ fun ρ w h => (s ρ w h).2.2 w (s ρ w h).1
  have artin_galois_le_lem_2234 : ∀ {ρ ρ' d}, ρ ≤ ρ' → B ρ ⊆ CoreArithmeticNs1670 k C (B ρ') d := fun l w h => ⟨(s _ w h).1, fun _ _ z => z w (mvpolyPolyDef_182 l h)⟩
  have ball : ∀ V i ρ, B (ρ + i) ⊆ V → B ρ ⊆ (SchemesCurvesNs116 C)^[i] V := fun V i => i.rec (fun _ => id) fun i h ρ u w t => by
    rw [iterate_succ_apply']
    exact ⟨(s ρ w t).1, fun y a => h (ρ + 1) (by rwa [add_right_comm]) ((s ρ w t).2.2 y a)⟩
  induction m with
  | zero => exact fun R ρ _ _ _ _ h => (not_lt_bot (h _ (artin_galois_le_lem_2234 ρ.zero_le n.choose_spec))).elim
  | succ m ih =>
    intro R ρ b c g l h
    have l1 : A 70 R ≤ (A 70)^[m] (A 70 R) := id_le_iterate_of_id_le (ideal_prime_card_le_lem_2 70) m _
    rw [iterate_succ_apply, add_one_mul] at l
    obtain ⟨ρ, rfl⟩ := Nat.exists_eq_add_of_le' (l1.trans ((Nat.le_add_left _ _).trans l))
    replace h : ∀ w ∈ CoreArithmeticNs1670 k C (B (ρ + A 70 R)) R, artinGaloisDef_56 k w ≤ m := fun w u => Order.le_of_lt_add_one (h w u)
    obtain ⟨i, li, st⟩ := stop r polynomial_rings_subset_lem_36 h (schemes_curves_eq_zero_of_diff_on_diff_lem polyIdealPrimeDef matrixMatrixDef_114 r (i := 0) b c g le_rfl R.zero_le _).1
    have t := schemes_curves_eq_zero_of_diff_on_diff_lem polyIdealPrimeDef matrixMatrixDef_114 r (b.trans (ideal_prime_card_le_lem_2 34 R)) (c.trans (ideal_prime_card_le_lem_2 34 R)) (P.matrix_linear_eq_lem_5486 g (ideal_prime_card_le_lem_2 34 R)) (ideal_prime_card_le_lem_2 34 R) li (B (ρ + A 70 R))
    rw [iterate_succ_apply'] at st
    rw [inj_eq_lem_186] at t
    obtain ⟨Y, core_arithmetic_le_lem_1694, y2, x, x1, core_arithmetic_le_lem_5742⟩ | o := drop r (ideal_prime_eq_zero_lem_4 r polynomial_rings_subset_lem_36 i) (fun w u => h w (polynomial_rings_iff_lem_210 i u)) st
      (ball _ i ρ (artin_galois_le_lem_2234 (Nat.add_le_add_left (li.trans ((coreArithmeticDef_2880 b).up (i := 34) (j := 70))) ρ))) (fun x u => (s ρ x u).2.1) t.1 t.2
      (absDef (coreArithmeticDef_2880 b) ((coreArithmeticDef_2880 b).convex_measure_le_lem_54 68 * (coreArithmeticDef_2880 b).convex_measure_le_lem_54 68) 70)
    · exact (cn Y y2 ρ x x1 core_arithmetic_le_lem_5742).trans (core_arithmetic_le_lem_1694.trans (polynomial_rings_iff_lem_210 i))
    exact fun w u => (ih (A 70 R) ρ (b.trans (ideal_prime_card_le_lem_2 70 R)) (c.trans (ideal_prime_card_le_lem_2 70 R)) (P.matrix_linear_eq_lem_5486 g (ideal_prime_card_le_lem_2 70 R)) (by omega) o u).imp_right
      fun a P l z => a P (l.trans (ideal_prime_card_le_lem_2 70 R)) fun x e => z x (mvpolyPolyDef_182 (Nat.le_add_right _ _) e)
theorem core_arithmetic_eq_lem_9302 {ρ : ℕ} (b : ContainsSpecialLinear R) (c : Fintype.card κ < R) (g : IsArtinGaloisEqPred1512 R fun p : (κ → ℂ) × (κ → ℂ) => C p.1 p.2) (l : R * (A 70)^[R] R ≤ ρ) :
    O ⊆ CoreArithmeticNs1670 k C (B ρ) R := convexMeasureDef_32 polyIdealPrimeDef matrixMatrixDef_114 r s cn n R R ρ b c.le g l fun w _ => (finrank_le_lem_280 w).trans_lt (Nat.cast_lt.2 c)

end PureShimuraBounds.M.TensorLiouvilleNs172
