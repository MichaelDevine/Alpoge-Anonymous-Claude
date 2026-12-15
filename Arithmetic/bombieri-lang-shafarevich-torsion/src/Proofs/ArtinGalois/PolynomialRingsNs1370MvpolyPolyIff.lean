import Proofs.PolynomialRings.PolynomialRingsNs1370CombinatoricsGraphNs544
import Proofs.ArtinGalois.PolynomialRingsNs1370ComplexAnalyticNs108
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial hiding funext
open Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
noncomputable section

theorem mvpoly_poly_iff_lem_44 {p q : ℕ → Prop} (h : (∀ᶠ n in convexMeasureDef_686, p n) → ∀ᶠ n in convexMeasureDef_686, q n) : ∀ᶠ n in convexMeasureDef_686, p n → q n :=
  Ultrafilter.eventually_imp.2 h
namespace ArtinGaloisNs56
variable {δ : ℕ} (S : ArtinGaloisNs56 δ) {τ τ' : Type}
theorem artin_galois_iff_of_mvpoly_poly_lem_36 {R : Finset (MvPolynomial MatrixLinearNs848 S.PolynomialRingsStruct14)} {y : Fin 3 → Q} {s : Fin 2 → Q} :
    CoreArithmeticNs1934 R y s ↔ ∀ᶠ n in convexMeasureDef_686, MatrixLinearNs2716 R (S.sum_iff_lem n) (suppCoeffDef n y) (suppCoeffDef n s) := by
  unfold MatrixLinearNs2716
  rw [eventually_all_finset]
  refine forall₂_congr fun P _ => S.mvpoly_poly_iff_lem_6.trans (eventually_congr (.of_forall fun n => ?_))
  rw [show suppCoeffDef n (Sum.elim y s) = Sum.elim (suppCoeffDef n y) (suppCoeffDef n s) from funext fun i => by cases i <;> rfl]
theorem artin_galois_eventually_of_mvpoly_poly_lem_6 [Finite τ'] (y : τ → Q) (A : τ' → MvPolynomial τ S.PolynomialRingsStruct14) :
    ∀ᶠ n in convexMeasureDef_686, suppCoeffDef n (fun i => aeval y (A i)) = fun i => eval (suppCoeffDef n y) (S.sum_iff_lem n (A i)) :=
  (eventually_all.2 fun i => S.artin_galois_iff_of_mvpoly_poly_lem_68 y (A i)).mono fun _ => funext
theorem coeff_mem_of_mvpoly_poly_lem_30 {G : MvPolynomial τ S.PolynomialRingsStruct14} {n : ℕ} {F : IntermediateField ℚ ArtinGaloisStruct462}
    (h : ∀ a ∈ G.coeffs, IsMvpolyPolyCoeffEventuallyPred (a : Q) n ∈ F) (α : τ →₀ ℕ) : (S.sum_iff_lem n G).coeff α ∈ F := by
  rw [sum_iff_lem, mvpoly_poly_supp_eventually_lem]
  split_ifs with q
  · rw [coeff_map]
    exact h _ (coeff_mem_coeffs α fun z => mem_support_iff.1 q (by rw [coeff_map, z, map_zero]))
  · exact zero_mem _
theorem artin_galois_mem_of_mvpoly_poly_lem_58 {P : MvPolynomial MatrixLinearNs848 S.PolynomialRingsStruct14} {e : ℕ × ℕ} (h : PolynomialRingsNs2090 P e) (n : ℕ) : PolynomialRingsNs2090 (S.sum_iff_lem n P) e :=
  fun _ a => h.map (algebraMap S.PolynomialRingsStruct14 Q) (weighted_homog_supp_coeff_ne_zero_lem a)
theorem artin_galois_mem_lem_414 (n : ℕ) (j : ℤ) (t : Fin 2 → (S.d n).K) (i : MatrixLinearNs848) :
    Sum.elim (IsConvexMeasureExistsPred2 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t) i ∈ (S.d n).σ.range := by
  cases i
  exacts [⟨_, (matrix_linear_iff_of_mvpoly_poly_lem_4 _ _ _).symm⟩, ⟨_, rfl⟩]
end ArtinGaloisNs56

theorem artin_galois_eq_lem_8570 : IsPolynomialRingsEqPred1594 := fun pp δ S f hf j l ψ R A e artin_galois_exists_lem_268 hA hY => by
  classical
  obtain ⟨B, k, pre⟩ := finrank_card_exists_of_mvpoly_poly_lem_2 pp artin_galois_exists_lem_268.pos.2
  choose! coreArithmeticDef_660 hP using artin_galois_exists_lem_268.prop_fld_2218
  obtain ⟨c, E, ext, mem⟩ := S.fin (Finset.univ.biUnion fun i : Fin 2 => (ψ.F i).coeffs ∪ (A i).coeffs)
  obtain ⟨n₀, num⟩ := polynomial_rings_le_lem_1930 (R.sup fun P => (coreArithmeticDef_660 P).1) B c k e.1 e.2
  have h0 : ∀ y : Fin 3 → Q, ∀ᶠ n in convexMeasureDef_686, suppCoeffDef n ((f.pow l).matrix_linear_exists_lem_20 y) = ((S.d n).f.up (S.d n).σ)^[l] (suppCoeffDef n y) := fun y =>
    ((S.artin_galois_eventually_of_mvpoly_poly_lem_6 y (f.pow l).F).and (hf.pow l)).mono fun _ a => a.1.trans (a.2 _)
  have h1 : ∀ᶠ n in convexMeasureDef_686, ∀ z : MatrixLinearNs848 → ArtinGaloisStruct462, MatrixLinearNs2716 R (S.sum_iff_lem n) (z ∘ .inl) (z ∘ .inr) →
      MatrixLinearNs2716 R (S.sum_iff_lem n) (((S.d n).f.up (S.d n).σ)^[l] (z ∘ .inl)) fun i => eval (z ∘ .inr) (S.sum_iff_lem n (ψ.F i)) :=
    polynomial_rings_eventually_lem_46 fun z : MatrixLinearNs848 → Q => mvpoly_poly_iff_lem_44 fun q => by
      filter_upwards [S.artin_galois_iff_of_mvpoly_poly_lem_36.1 (artin_galois_exists_lem_268.polynomial_rings_prop_lem_2010 (z ∘ .inl) (z ∘ .inr) (S.artin_galois_iff_of_mvpoly_poly_lem_36.2 q)), h0 (z ∘ .inl),
        S.artin_galois_eventually_of_mvpoly_poly_lem_6 (z ∘ .inr) ψ.F] with n a b c
      exact (congrArg₂ (MatrixLinearNs2716 R (S.sum_iff_lem n)) b c).mp a
  have h2 : ∀ᶠ n in convexMeasureDef_686, ∀ z : MatrixLinearNs848 → ArtinGaloisStruct462, (∀ s, MatrixLinearNs2716 R (S.sum_iff_lem n) (((S.d n).f.up (S.d n).σ)^[l] (z ∘ .inl)) s) →
      MatrixLinearNs2716 R (S.sum_iff_lem n) (z ∘ .inl) (z ∘ .inr) := polynomial_rings_eventually_lem_46 fun z : MatrixLinearNs848 → Q => mvpoly_poly_iff_lem_44 fun q =>
    S.artin_galois_iff_of_mvpoly_poly_lem_36.1 (artin_galois_exists_lem_268.base' (z ∘ .inl) (z ∘ .inr) fun s => S.artin_galois_iff_of_mvpoly_poly_lem_36.2 ((q.and (h0 (z ∘ .inl))).mono fun n a =>
      (congrArg (MatrixLinearNs2716 R (S.sum_iff_lem n) · _) a.2).mpr (a.1 _)))
  have h3 : ∀ᶠ n in convexMeasureDef_686, ∀ s : Fin 2 → ArtinGaloisStruct462, (∀ i, eval s (S.sum_iff_lem n (ψ.F i)) = 0) → s = 0 :=
    polynomial_rings_eventually_lem_46 fun s : Fin 2 → Q => mvpoly_poly_iff_lem_44 fun q => by
      obtain rfl : s = 0 := by_contra fun s0 => ψ.matrix_linear_ne_zero_lem_514 s0 (funext fun i =>
        S.mvpoly_poly_iff_lem_6.2 (q.mono fun _ a => a i))
      exact core_arithmetic_eq_zero_lem_248.mono fun _ a => funext fun _ => a
  have h4 : ∀ᶠ n in convexMeasureDef_686, ∀ z : MatrixLinearNs848 → ArtinGaloisStruct462, (∃ t ∈ (S.d n).C.X (S.core_arithmetic_eq_of_matrix_lem_476 n j),
      z = Sum.elim (IsConvexMeasureExistsPred2 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)) →
      MatrixLinearNs2716 R (S.sum_iff_lem n) (z ∘ .inl) fun i => eval z (S.sum_iff_lem n (A i)) := polynomial_rings_eventually_lem_46 fun z : MatrixLinearNs848 → Q => mvpoly_poly_iff_lem_44 fun q => by
    let z' : MatrixLinearNs848 → S.PolynomialRingsStruct14 := fun i => ⟨z i, S.artin_galois_mem_lem_786 (q.mono fun n ⟨t, _, a⟩ => by
      have := S.artin_galois_mem_lem_414 n j t i
      rwa [← a] at this)⟩
    have w := (inj_iff_lem_16 (L := Q)).2 (hY z' q)
    rw [show (fun i => algebraMap S.PolynomialRingsStruct14 Q (eval z' (A i))) = fun i => aeval z (A i) from
      funext fun i => S.mvpoly_poly_eventually_lem z' (A i)] at w
    exact ((S.artin_galois_iff_of_mvpoly_poly_lem_36.1 w).and (S.artin_galois_eventually_of_mvpoly_poly_lem_6 z A)).mono fun n a => (congrArg (MatrixLinearNs2716 R (S.sum_iff_lem n) _) a.2).mp a.1
  have key : ∀ᶠ n in convexMeasureDef_686, (∀ t s, MatrixLinearNs2716 R (S.sum_iff_lem n) (IsConvexMeasureExistsPred2 (S.ι n j) t) s) ∨ ∃ c : Fin 2 → ArtinGaloisStruct462, c ≠ 0 ∧
      ∀ t : Fin 2 → ArtinGaloisStruct462, ∑ i, c i * eval (Sum.elim (IsConvexMeasureExistsPred2 (S.ι n j) t) t) (S.sum_iff_lem n (A i)) = 0 := by
    filter_upwards [h1, h2, h3, h4, ext, mem, S.artin_galois_eventually_lem_76 j 0, polynomial_rings_eventually_lem_32 n₀] with n h1 h2 h3 h4 ext mem core_arithmetic_eq_of_matrix_lem_476 ge
    obtain ⟨T, card, MatrixLinearNs2180, hT⟩ := pre (E n).F (algebraMap _ ArtinGaloisStruct462) (fun i => S.sum_iff_lem n (ψ.F i))
      (fun i => S.artin_galois_iff_lem_698 (ψ.hom i) n) h3 fun i α => ⟨⟨_, S.coeff_mem_of_mvpoly_poly_lem_30 (fun a q => mem a (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_union_left _ q⟩)) α⟩, rfl⟩
    have le : S.core_arithmetic_eq_of_matrix_lem_476 n j ≤ 3 * (S.d n).J := by omega
    rw [show (S.d n).f.up (S.d n).σ = ((S.d n).f.artinGaloisDef_16.map (S.d n).σ).arithmeticAction from
      funext fun y => funext fun i => (eval_map _ _ _).symm] at h1 h2
    refine polynomial_rings_prop_of_mvpoly_poly_lem_336 ((S.d n).f.artinGaloisDef_16.map (S.d n).σ) (S.card_abs_prod_le_lem n j).hom.1 ((matrix_lt_lem_104 (S.d n).σ).2 ((S.d n).C.gen _ le).1) artin_galois_exists_lem_268.pos.1 ?_
      (fun P r => ⟨coreArithmeticDef_660 P, Finset.le_sup (f := fun P => (coreArithmeticDef_660 P).1) r, S.artin_galois_mem_of_mvpoly_poly_lem_58 (hP P r) n⟩)
      (ψ := fun s i => eval s (S.sum_iff_lem n (ψ.F i))) (fun y s => h1 (Sum.elim y s)) (fun y s => h2 (Sum.elim y s))
      (fun i => S.artin_galois_mem_of_mvpoly_poly_lem_58 (hA i) n) MatrixLinearNs2180 ?_
      (num n ge _ _ _ _ _ finrank_pos (S.d n).matrix_linear_le_lem_14 ((S.d n).C.le _ le) ext.2 card)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨t0, a, b, c, lt, q⟩ := ((S.d n).C.gen _ le).2 t ht
      refine ⟨fun z => t0 (funext fun i => (map_eq_zero (S.d n).σ).1 (congrFun ((S.card_abs_prod_le_lem n j).nz _ (congrFun z)) i)),
        a, b - a, (S.d n).σ c, by omega, ?_⟩
      have combinatorics_graph_eq_lem_5482 : IsConvexMeasureExistsPred2 (S.ι n j) ((S.d n).σ ∘ t) = (S.d n).σ ∘ fun i => eval t (((S.d n).C.C (S.core_arithmetic_eq_of_matrix_lem_476 n j)).ι i) :=
        funext fun i => matrix_linear_iff_of_mvpoly_poly_lem_4 _ _ _
      have it := fun a => (congrArg _ combinatorics_graph_eq_lem_5482).trans (polynomial_rings_eq_lem_5626 (S.d n).f.artinGaloisDef_16 (S.d n).σ a _)
      rw [Nat.add_sub_cancel' lt.le]
      exact (it b).trans ((congrArg ((S.d n).σ ∘ ·) q).trans ((polynomial_rings_eq_lem_5830 _ c _).trans
        (congrArg ((S.d n).σ c • ·) (it a).symm)))
    · rintro _ ⟨t, ht, rfl⟩
      have a1 := h4 _ ⟨t, ht, rfl⟩
      rw [Sum.elim_comp_inl] at a1
      have a2 : ∀ i, eval (Sum.elim (IsConvexMeasureExistsPred2 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)) (S.sum_iff_lem n (A i)) ∈ (E n).F :=
        fun i => eval_mem (fun α _ => S.coeff_mem_of_mvpoly_poly_lem_30 (fun a q => mem a
          (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ q⟩)) α)
            fun i => (S.artin_galois_mem_lem_414 n j t i).elim fun x e => by rw [← e]; exact ext.1 x
      exact ⟨a1, hT _ fun i => ⟨⟨_, a2 i⟩, rfl⟩⟩
  rcases Ultrafilter.eventually_or.1 key with q | q
  · refine .inl fun z hz s => (inj_iff_lem_16 (L := Q)).1 (S.artin_galois_iff_of_mvpoly_poly_lem_36.2 ((q.and hz).mono fun n ⟨a, t, _, b⟩ => ?_))
    exact (congrArg (MatrixLinearNs2716 R (S.sum_iff_lem n) · _) (funext fun i => congrFun b (.inl i))).mpr (a _ _)
  obtain ⟨c, hc⟩ := q.choice
  obtain ⟨c' : Fin 2 → Q, e'⟩ := polynomial_rings_eventually_lem_4 c
  refine .inr (sum_ne_zero_lem_92 (algebraMap S.PolynomialRingsStruct14 Q) (fun z i => eval z (A i)) (c := c') (fun z => ?_) fun z hz => ?_)
  · subst z
    obtain ⟨n, ⟨a, b⟩, d⟩ := ((hc.and e').and (core_arithmetic_eq_zero_lem_248 (K := ArtinGaloisStruct462))).exists
    exact a.1 (b.symm.trans (funext fun _ => d))
  rw [Fin.sum_univ_two, show algebraMap S.PolynomialRingsStruct14 Q (eval z (A 0)) = _ from S.mvpoly_poly_eventually_lem z _,
    show algebraMap S.PolynomialRingsStruct14 Q (eval z (A 1)) = _ from S.mvpoly_poly_eventually_lem z _]
  generalize hw : (fun i => (z i : Q)) = w
  refine polynomial_rings_iff_lem_116.2 ?_
  filter_upwards [hc, e', hz, polynomial_rings_eventually_lem_44 (c' 0 * aeval w (A 0)) (c' 1 * aeval w (A 1)), polynomial_rings_eventually_lem_20 (c' 0) (aeval w (A 0)),
    polynomial_rings_eventually_lem_20 (c' 1) (aeval w (A 1)), S.artin_galois_iff_of_mvpoly_poly_lem_68 w (A 0), S.artin_galois_iff_of_mvpoly_poly_lem_68 w (A 1)] with n a b ⟨t, _, d⟩ r1 r2 matrix_linear_le_lem_238 matrix_linear_le_lem_1950 val_fld_864
  have := a.2 ((S.d n).σ ∘ t)
  rw [Fin.sum_univ_two, ← b, ← d, hw] at this
  exact r1.trans ((congrArg₂ (· + ·) (r2.trans (congrArg _ matrix_linear_le_lem_1950)) (matrix_linear_le_lem_238.trans (congrArg _ val_fld_864))).trans this)

end
end ArtinGaloisNs2890.PolynomialRingsNs1370
