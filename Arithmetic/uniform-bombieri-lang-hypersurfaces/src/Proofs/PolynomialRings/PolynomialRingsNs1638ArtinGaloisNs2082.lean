import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.ArtinGaloisNs2964ArtinGaloisLe
import Proofs.PolynomialRings.BMvpolyPolyEqPart3
set_option autoImplicit false
open PolynomialRingsNs ArtinGaloisNs2408 TensorLiouvilleNs102 MatrixLinearNs360.EffectiveForm
open MvPolynomial (aeval optionEquivLeft)
open PolynomialRingsNs1172.B.Z (mvpoly_poly_eq_lem_672 inj_coeff_le_of_mvpoly_poly_lem polynomial_rings_eq_of_mvpoly_poly_lem_1084)
noncomputable section

namespace ArtinGaloisNs2964.PolynomialRingsNs1638
variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] {O : ValuationSubring Ω} {u u' : Ω} {c c' : AlgebraicNumbers} {p : Polynomial Ω} {p' : Polynomial AlgebraicNumbers}
def ArtinGaloisNs2082 (O : ValuationSubring Ω) (u : Ω) (c : AlgebraicNumbers) : Prop := O.valuation (u - algebraMap AlgebraicNumbers Ω c) < 1
omit [Algebra AlgebraicNumbers Ω] in
theorem matrix_linear_le_lem_2338 (h : O.valuation u < 1) (h' : O.valuation u' ≤ 1) : O.valuation (u * u') < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' h').trans_lt h
omit [Algebra AlgebraicNumbers Ω] in
theorem tensor_liouville_prop_lem_2 (p0 : p ≠ 0) (h : ∀ i ∈ p.support, O.valuation (p.coeff i) = 1) (e : p.eval u = 0) (u0 : u ≠ 0) :
    O.valuation u = 1 := by_contra fun n => by
  have v0 : 0 < O.valuation u := (Valuation.pos_iff _).2 u0
  obtain ⟨j, hj, m⟩ := p.support.exists_max_image (fun i => O.valuation u ^ i) (Polynomial.support_nonempty.2 p0)
  have t : ∀ i ∈ p.support, O.valuation (p.coeff i * u ^ i) = O.valuation u ^ i := fun i s => by rw [map_mul, map_pow, h i s, one_mul]
  have := O.valuation.map_sum_eq_of_lt (f := fun i => p.coeff i * u ^ i) hj fun i s => by
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 s
    rw [t i a, t j hj]
    exact (m i a).lt_of_ne fun q => b (Finset.mem_singleton.2 (pow_right_injective₀ v0 n q))
  rw [Polynomial.eval_eq_sum, Polynomial.sum] at e
  rw [e, t j hj, map_zero] at this
  exact (pow_pos v0 j).ne this
omit [Algebra AlgebraicNumbers Ω] in
theorem val_mem_lem (sp : p.Splits) (h : ∀ z ∈ p.roots, 1 ≤ O.valuation (u - z)) (l : O.valuation (u' - u) ≤ 1) :
    O.valuation (p.eval u') ≤ O.valuation (p.eval u) := by
  rw [sp.eval_eq_prod_roots, sp.eval_eq_prod_roots, map_mul, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  refine mul_le_mul' le_rfl (Multiset.prod_map_le_prod_map _ _ fun z m => ?_)
  have := O.valuation.map_add_le (l.trans (h z m)) le_rfl
  rwa [sub_add_sub_cancel] at this
theorem add (h : ArtinGaloisNs2082 O u c) (h' : ArtinGaloisNs2082 O u' c') : ArtinGaloisNs2082 O (u + u') (c + c') := by
  unfold ArtinGaloisNs2082; rw [map_add, add_sub_add_comm]; exact O.valuation.map_add_lt h h'
theorem self (c : AlgebraicNumbers) : ArtinGaloisNs2082 O (algebraMap AlgebraicNumbers Ω c) c := by simp [ArtinGaloisNs2082]
theorem combinatorics_graph_eq_lem_5482 (h : ∀ i, ArtinGaloisNs2082 O (p.coeff i) (p'.coeff i)) (l : O.valuation u ≤ 1) :
    O.valuation (p.eval u - (p'.map (algebraMap AlgebraicNumbers Ω)).eval u) < 1 := by
  rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
  exact O.valuation.map_sum_lt one_ne_zero fun i _ => matrix_linear_le_lem_2338 (by rw [Polynomial.coeff_sub, Polynomial.coeff_map]; exact h i)
    (by rw [map_pow]; exact pow_le_one' l i)
theorem mvpoly_poly_eq_lem_1066 (c : AlgebraicNumbers) : (p'.map (algebraMap AlgebraicNumbers Ω)).eval (algebraMap AlgebraicNumbers Ω c) = algebraMap AlgebraicNumbers Ω (p'.eval c) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
section
variable (IsAbelianHeightsLePred24 : ∀ c, algebraMap AlgebraicNumbers Ω c ∈ O)
include IsAbelianHeightsLePred24
theorem witt_subspace_le_of_fin_place_ideal_lem_2 (c : AlgebraicNumbers) : O.valuation (algebraMap AlgebraicNumbers Ω c) ≤ 1 := (O.valuation_le_one_iff _).2 (IsAbelianHeightsLePred24 c)
theorem matrix_linear_le_lem_506 (h : c ≠ 0) : O.valuation (algebraMap AlgebraicNumbers Ω c) = 1 := (witt_subspace_le_of_fin_place_ideal_lem_2 IsAbelianHeightsLePred24 c).antisymm (not_lt.1 fun l => by
  have := matrix_linear_le_lem_2338 l (witt_subspace_le_of_fin_place_ideal_lem_2 IsAbelianHeightsLePred24 c⁻¹)
  rw [← map_mul, mul_inv_cancel₀ h, map_one, map_one] at this
  exact this.false)
theorem le (h : ArtinGaloisNs2082 O u c) : O.valuation u ≤ 1 := by
  have := O.valuation.map_add_le (le_of_lt h) (witt_subspace_le_of_fin_place_ideal_lem_2 IsAbelianHeightsLePred24 c)
  rwa [sub_add_cancel] at this
theorem mvpoly_poly_eq_lem (h : ArtinGaloisNs2082 O u c) (n : c ≠ 0) : O.valuation u = 1 :=
  (O.valuation.map_eq_of_sub_lt (lt_of_lt_of_eq h (matrix_linear_le_lem_506 IsAbelianHeightsLePred24 n).symm)).trans (matrix_linear_le_lem_506 IsAbelianHeightsLePred24 n)
theorem mul (h : ArtinGaloisNs2082 O u c) (h' : ArtinGaloisNs2082 O u' c') : ArtinGaloisNs2082 O (u * u') (c * c') := by
  unfold ArtinGaloisNs2082
  rw [show u * u' - algebraMap AlgebraicNumbers Ω (c * c') = (u - algebraMap AlgebraicNumbers Ω c) * u' + (u' - algebraMap AlgebraicNumbers Ω c') * algebraMap AlgebraicNumbers Ω c by
    rw [map_mul]; ring]
  exact O.valuation.map_add_lt (matrix_linear_le_lem_2338 h (le IsAbelianHeightsLePred24 h')) (matrix_linear_le_lem_2338 h' (witt_subspace_le_of_fin_place_ideal_lem_2 IsAbelianHeightsLePred24 c))
theorem core_arithmetic_eq_lem_90 (h : ArtinGaloisNs2082 O u c) (n : c ≠ 0) : ArtinGaloisNs2082 O u⁻¹ c⁻¹ := by
  have e := mvpoly_poly_eq_lem IsAbelianHeightsLePred24 h n
  have u0 : u ≠ 0 := by rintro rfl; simp at e
  have c0 := (map_ne_zero (algebraMap AlgebraicNumbers Ω)).2 n
  unfold ArtinGaloisNs2082
  rw [show u⁻¹ - algebraMap AlgebraicNumbers Ω c⁻¹ = (u - algebraMap AlgebraicNumbers Ω c) * -(u⁻¹ * algebraMap AlgebraicNumbers Ω c⁻¹) by rw [map_inv₀]; field_simp; ring]
  exact matrix_linear_le_lem_2338 h (by rw [Valuation.map_neg, map_mul, map_inv₀, e, inv_one, one_mul]; exact witt_subspace_le_of_fin_place_ideal_lem_2 IsAbelianHeightsLePred24 _)
theorem matrix_linear_eq_lem_120 {R κ : Type} [CommRing R] {_ : Algebra R AlgebraicNumbers} {_ : Algebra R Ω} (e : ∀ a, algebraMap R Ω a = algebraMap AlgebraicNumbers Ω (algebraMap R AlgebraicNumbers a))
    {w : κ → Ω} {ξ : κ → AlgebraicNumbers} (h : ∀ l, ArtinGaloisNs2082 O (w l) (ξ l)) (P : MvPolynomial κ R) : ArtinGaloisNs2082 O (aeval w P) (aeval ξ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, e]; exact self _
  | add p q hp hq => rw [map_add, map_add]; exact add hp hq
  | mul_X p i hp => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; exact mul IsAbelianHeightsLePred24 hp (h i)
theorem witt_subspace_eq_lem_2366 {κ : Type} {_ : Algebra ℤ AlgebraicNumbers} {_ : Algebra ℤ Ω} {w : κ → Ω} {ξ : κ → AlgebraicNumbers} (h : ∀ l, ArtinGaloisNs2082 O (w l) (ξ l)) (P : MvPolynomial κ ℤ) :
    ArtinGaloisNs2082 O (aeval w P) (aeval ξ P) := matrix_linear_eq_lem_120 IsAbelianHeightsLePred24 (fun a => by rw [eq_intCast, eq_intCast, map_intCast]) h P
theorem poly_coeff_mem_of_mvpoly_lem (h : ∀ i, ArtinGaloisNs2082 O (p.coeff i) (p'.coeff i)) (c : AlgebraicNumbers) : ArtinGaloisNs2082 O (p.eval (algebraMap AlgebraicNumbers Ω c)) (p'.eval c) := by
  have := combinatorics_graph_eq_lem_5482 h (witt_subspace_le_of_fin_place_ideal_lem_2 IsAbelianHeightsLePred24 c)
  rwa [mvpoly_poly_eq_lem_1066] at this
theorem matrix_linear_exists_of_poly_lem (h : ∀ i, ArtinGaloisNs2082 O (p.coeff i) (p'.coeff i)) (n : p' ≠ 0) (e : p.eval u = 0) (l : O.valuation u ≤ 1) : ∃ c, ArtinGaloisNs2082 O u c :=
  by_contra fun m => by
  obtain ⟨c, hc⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero p') n)
  have a := combinatorics_graph_eq_lem_5482 h l
  have b := val_mem_lem (O := O) (u := u) ((IsAlgClosed.splits p').map (algebraMap AlgebraicNumbers Ω)) (fun z s => by
    rw [(IsAlgClosed.splits p').roots_map] at s
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 s
    exact not_lt.1 fun v => m ⟨c, v⟩) (O.valuation.map_sub_le (witt_subspace_le_of_fin_place_ideal_lem_2 IsAbelianHeightsLePred24 c) l)
  rw [e, zero_sub, Valuation.map_neg] at a
  rw [mvpoly_poly_eq_lem_1066, matrix_linear_le_lem_506 IsAbelianHeightsLePred24 hc] at b
  exact a.not_ge b
theorem lift [IsAlgClosed Ω] (h : ∀ i, ArtinGaloisNs2082 O (p.coeff i) (p'.coeff i)) (n : p' ≠ 0) (e : p'.eval c = 0) : ∃ z, p.eval z = 0 ∧ ArtinGaloisNs2082 O z c :=
  by_contra fun m => by
  obtain ⟨c', hc⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero p') n)
  have a := poly_coeff_mem_of_mvpoly_lem IsAbelianHeightsLePred24 h c
  have b := val_mem_lem (O := O) (IsAlgClosed.splits p) (fun z s => not_lt.1 fun v => m ⟨z, Polynomial.isRoot_of_mem_roots s,
    (O.valuation.map_sub_swap _ _).trans_lt v⟩) (O.valuation.map_sub_le (witt_subspace_le_of_fin_place_ideal_lem_2 IsAbelianHeightsLePred24 c') (witt_subspace_le_of_fin_place_ideal_lem_2 IsAbelianHeightsLePred24 c))
  rw [ArtinGaloisNs2082, e, map_zero, sub_zero] at a
  rw [mvpoly_poly_eq_lem IsAbelianHeightsLePred24 (poly_coeff_mem_of_mvpoly_lem IsAbelianHeightsLePred24 h c') hc] at b
  exact a.not_ge b
end

theorem val : IsFinrankLogAbsExistsPred := fun Ω τ _ _ _ _ G M => by
  have k : ∀ {u c}, ArtinGaloisNs2082 M.O u c → M.ConvexMeasureNs74 u ∧ M.val u = c := fun h => by
    obtain rfl := M.spec _ _ h
    exact ⟨h, rfl⟩
  refine ⟨fun g u l ⟨_, H, h0, hb, he⟩ => ?_, fun κ w h => ⟨fun P => k (matrix_linear_eq_lem_120 M.IsAbelianHeightsLePred24 (fun _ => rfl) h P), fun P => k (witt_subspace_eq_lem_2366 M.IsAbelianHeightsLePred24 h P)⟩,
    fun u h n => k (core_arithmetic_eq_lem_90 M.IsAbelianHeightsLePred24 h n), fun p p' c h n e => (lift M.IsAbelianHeightsLePred24 (fun i => (h i).2 ▸ (h i).1) n e).imp fun z v => ⟨v.1, k v.2⟩⟩
  obtain rfl | u0 := eq_or_ne u 0
  · exact ⟨(k (c := 0) (by simp [ArtinGaloisNs2082])).1, fun _ => rfl⟩
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1084, Polynomial.eval₂_eq_eval_map] at he
  replace h0 := Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h0)
  replace hb := fun j => mvpoly_poly_eq_lem_672 (inj_coeff_le_of_mvpoly_poly_lem hb j) l
  generalize optionEquivLeft ℤ τ H = q at he h0 hb
  have ne : ∀ j, q.coeff j ≠ 0 → aeval (fun t => M.val (M.y t)) (q.coeff j) ≠ 0 := fun j n e => M.gen ⟨_, n, hb j, e⟩
  have un : ∀ j, q.coeff j ≠ 0 → M.O.valuation (aeval M.y (q.coeff j)) = 1 := fun j n => mvpoly_poly_eq_lem M.IsAbelianHeightsLePred24 (witt_subspace_eq_lem_2366 M.IsAbelianHeightsLePred24 M.pt _) (ne j n)
  have v := tensor_liouville_prop_lem_2 (O := M.O) (fun e => by
    have a := un _ h0
    have b : aeval M.y (q.coeff q.natDegree) = 0 := (Polynomial.coeff_map _ _).symm.trans (congrArg (Polynomial.coeff · _) e)
    rw [b, map_zero] at a
    exact zero_ne_one a) (fun i s => (congrArg _ (Polynomial.coeff_map _ _)).trans
      (un i (Polynomial.mem_support_iff.1 (Polynomial.support_map_subset _ _ s)))) he u0
  obtain ⟨c, hc⟩ := matrix_linear_exists_of_poly_lem (p' := q.map (aeval (fun t => M.val (M.y t)) : _ →ₐ[ℤ] AlgebraicNumbers)) M.IsAbelianHeightsLePred24 (fun i => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact witt_subspace_eq_lem_2366 M.IsAbelianHeightsLePred24 M.pt _)
    (fun e => ne _ h0 ((Polynomial.coeff_map _ _).symm.trans (congrArg (Polynomial.coeff · _) e))) he v.le
  refine ⟨(k hc).1, fun e => ?_⟩
  rw [ArtinGaloisNs2082, ← (k hc).2, e, map_zero, sub_zero, v] at hc
  exact hc.false.elim
end ArtinGaloisNs2964.PolynomialRingsNs1638
