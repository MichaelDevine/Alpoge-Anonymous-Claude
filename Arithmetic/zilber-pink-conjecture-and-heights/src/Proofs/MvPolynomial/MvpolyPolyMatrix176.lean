import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq10
import Proofs.MvPolynomial.MvpolyPolyMatrixLe28
import Proofs.Matrix.MatrixTraceSubmoduleEq15
import Proofs.Matrix.MatrixLinearMapSubgroup2

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace aux_sym_6671.aux_sym_2639.AuxNs3977
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_5562 aux_sym_6671.aux_sym_2902.aux_sym_463
open aux_sym_7836 (aux_sym_10647)
open W (aux_sym_816 AuxNs79)
open aux_sym_2962.AuxNs5446 (aux_iff_lem_1971)
variable {D : AuxStruct54} {U V : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ} {t : aux_sym_3583 D.n ℚ} {γ : aux_sym_5527 D.n} {δ : aux_sym_5046 D.n ℚ} {M N d : ℕ} {f g : ℕ → ℕ}

def aux_sym_207 (f : ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ T, f T = p.eval T
theorem aux_sym_207.aux_decl_6 : aux_sym_207 fun T => T := ⟨.X, fun _ => Polynomial.eval_X.symm⟩
theorem aux_sym_207.aux_sym_2745 (a : ℕ) : aux_sym_207 fun _ => a := ⟨.C a, fun _ => Polynomial.eval_C.symm⟩
theorem aux_sym_207.add (a : aux_sym_207 f) (b : aux_sym_207 g) : aux_sym_207 fun T => f T + g T := by
  exact a.elim fun p a => b.elim fun q b => ⟨p + q, fun T => by rw [Polynomial.eval_add, ← a, ← b]⟩
theorem aux_sym_207.mul (a : aux_sym_207 f) (b : aux_sym_207 g) : aux_sym_207 fun T => f T * g T := by
  exact a.elim fun p a => b.elim fun q b => ⟨p * q, fun T => by rw [Polynomial.eval_mul, ← a, ← b]⟩
theorem aux_sym_207.pow (a : aux_sym_207 f) (k : ℕ) : aux_sym_207 fun T => f T ^ k := by
  exact a.elim fun p a => ⟨p ^ k, fun T => by rw [Polynomial.eval_pow, ← a]⟩
theorem aux_sym_207.le (a : aux_sym_207 f) : ∃ c : ℕ, ∀ (T : ℕ) (s : ℝ), 0 ≤ s → T ≤ s + 1 → f T ≤ (s + 2) ^ c := by
  obtain ⟨p, a⟩ := a
  obtain ⟨c, h⟩ := aux_decl_11 p
  refine ⟨2 * c, fun T s s0 l => (Nat.cast_le.2 (a T ▸ h T)).trans ?_⟩
  rw [pow_mul, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; nlinarith) c

theorem aux_le_lem_9829 : D.aux_sym_5355 U x ≤ D.n := by
  exact (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem aux_lem_12688 (h : D.Hom D δ) (d : aux_sym_10647 N δ) : D.AuxNs199 D δ := by
  exact ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.2.1.isUnit)).trans (Fintype.card_fin _), rfl, h⟩
theorem aux_eq_lem_2494 (h : ∀ b, ad D.L ℚ t *ᵥ b = 0 → δ *ᵥ b = b) (k : aux_sym_8701 D x t) : aux_sym_816 δ x = x := by
  exact (aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 δ).mulVecLin .id)).2 (fun b m => (eq_of_matrix_lem_481 δ b).trans (congrArg aux_sym_8218 (h b m)))
    (aux_sym_2962.AuxNs5446.aux_decl_255.2 x k)
theorem complex_eq_lem_86 (δ : aux_sym_5046 D.n ℚ) : aux_sym_10278.aux_sym_9701 δ = (aux_sym_4062 δ).map Complex.ofReal := by
  exact Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm
theorem aux_sym_4255 (cn : aux_sym_10665.auxDef_10560) (lv : F.aux_sym_3085) (h : D.AuxNs199 D δ) (d : aux_sym_10647 N δ) (g : γ ∈ D.aux_sym_5807 (3 * N ^ 2)) :
    ∃ γ' ∈ D.aux_sym_5807 3, aux_sym_7836.aux_sym_3395 γ'.1 * δ = δ * aux_sym_7836.aux_sym_3395 γ.1 := by
  obtain ⟨-, d0, A, B, a, b⟩ := d
  have u := mul_nonsing_inv δ d0.isUnit
  have u' := nonsing_inv_mul δ d0.isUnit
  have k : ∀ β ∈ D.aux_sym_5807 (3 * N ^ 2), ∃ T : aux_sym_5046 D.n ℤ, aux_sym_2711 3 T 1 ∧ (Int.castRingHom ℚ).mapMatrix T = δ * aux_sym_7426 ℚ β * δ⁻¹ := fun β m => by
    choose S s using (((lv D _).1 β).1 m).2
    have e : aux_sym_7426 ℚ β = 1 + (3 * N ^ 2 : ℚ) • (Int.castRingHom ℚ).mapMatrix (of S) := Matrix.ext fun i j => by
      simpa [sub_eq_iff_eq_add', one_apply] using congrArg (Int.cast : ℤ → ℚ) (s i j)
    refine ⟨1 + 3 • (A * of S * B), fun i j => ⟨(A * of S * B) i j, by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩, ?_⟩
    rw [map_add, map_one, map_nsmul, map_mul, map_mul, show (Int.castRingHom ℚ).mapMatrix A = _ from a,
      show (Int.castRingHom ℚ).mapMatrix B = _ from b, e, mul_add, add_mul, mul_one, u]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨T, c, e⟩ := k γ g
  obtain ⟨T', -, e'⟩ := k _ (inv_mem g)
  have i : T * T' = 1 := map_injective (Int.castRingHom ℚ).injective_int (show (Int.castRingHom ℚ).mapMatrix _ =
    (Int.castRingHom ℚ).mapMatrix _ by
      rw [map_mul, map_one, e, e']
      linear_combination (norm := noncomm_ring) δ * aux_sym_7426 ℚ γ * u' * aux_sym_7426 ℚ γ⁻¹ * δ⁻¹ + δ * (aux_eq_lem_10532 (R := ℚ) γ).1 * δ⁻¹ + u)
  refine ⟨⟨T, T', i, mul_eq_one_comm.1 i⟩, ((lv D 3).1 _).2 ⟨aux_sym_2962.K.aux_lem_11536 cn ?_, c⟩, (congrArg (· * δ) e).trans (by
    rw [mul_assoc, u', mul_one]; rfl)⟩
  have r := aux_iff_lem_1971.1 h
  rw [show aux_sym_7426 ℝ _ = aux_sym_4062 ((Int.castRingHom ℚ).mapMatrix T) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, e, aux_eq_lem_15563, aux_eq_lem_15563,
    ← inv_eq_right_inv (aux_sym_2962.K.aux_eq_lem_15113 h)]
  exact aux_sym_10665.G.aux_sym_4497.mul (aux_sym_10665.G.aux_sym_4497.mul r (aux_iff_lem_1971.1 ((lv D 1).2 γ (aux_sym_298.aux_sym_9507.aux_lem_7335 g)))) ((cn D).2.1 _ r).1
theorem aux_lem_3410 (cn : aux_sym_10665.auxDef_10560) (aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3) (lv : F.aux_sym_3085) (aux_sym_6849 : F.aux_sym_11004) (g : γ ∈ D.aux_sym_5807 3) (o : D.aux_sym_5787 V y)
    (h : aux_sym_4818 D (D.aux_sym_5807 M) (V.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ y) d) : aux_sym_4818 D (D.aux_sym_5807 M) V y d := by
  obtain ⟨-, a, b⟩ := aux_sym_122.aux_sym_79 lv aux_sym_6849 (aux_sym_298.aux_sym_9507.aux_lem_7335 g) o
  have g' := aux_sym_298.aux_sym_9507.aux_lem_7335 (inv_mem g)
  rw [aux_sym_4818, b, ← a] at h
  refine fun k f m => (h k _ fun i => ((aux_sym_6198 D).2.2 _ k _ g').2.1 M (m i)).imp fun s e => ⟨e.1, fun z q => ?_⟩
  have := e.2 _ ⟨z, q, rfl⟩
  simp only [aux_sym_10665.aux_sym_120, ← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324, ← mul_div_assoc, ← Finset.sum_div] at this
  exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (aux_sym_10665.P.aux_sym_8275 cn g' (aux_sym_122.aux_sym_7798 (aux_sym_298.aux_sym_9507.aux_lem_7335 g) q.1)).1)
theorem lo {M' : ℕ} (a : M ∣ M') : D.aux_sym_5807 M' ≤ D.aux_sym_5807 M := by
  exact Subgroup.closure_mono fun _ h => ⟨h.1, aux_sym_9260 a h.2⟩
theorem aux_lem_9834 {M' d' : ℕ} (h : aux_sym_4818 D (D.aux_sym_5807 M') V y d) (a : M ∣ M') (b : d ≤ d') : aux_sym_4818 D (D.aux_sym_5807 M) V y d' := by
  exact fun k => aux_sym_8648.aux_lem_11280 (h k) (fun f m => ⟨m.1, fun γ c => m.2 γ (lo a c)⟩) le_rfl (Nat.mul_le_mul_right _ b)
theorem aux_sym_240 {S : aux_sym_10109} (aux_sym_5344 : aux_sym_10278.complexLogFinsetDef_2 S) (c : aux_sym_10278.AuxNs363 D) : ∃ w r z Δ, AuxNs79 D 3 w (r := r) z Δ := by
  obtain ⟨_, _, _, h⟩ := aux_sym_5344 D c D.n
  obtain ⟨_, _, _, _, _, _, _, _, c⟩ := c
  obtain ⟨w, e, -⟩ := (h D 1 ((aux_sym_9261 D.L ℤ).det.natAbs + 3) 3 c.cut.aux_sym_10990.1 le_rfl ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, by simp, by simp, fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) aux_eq_lem_4667).trans
      (one_mulVec y)) m, by simp, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ three_pos dvd_rfl le_add_self).1
  exact ⟨w, _, _, _, e⟩
theorem gen (aux_sym_10256 : F.aux_sym_3740) (o : D.aux_sym_5787 U y) (m : E.aux_sym_2561 D U) : ∃ P : MvPolynomial (Fin D.n) ℚ, P.totalDegree ≤ D.n ∧
    (∃ a ∈ U, MvPolynomial.eval a P ≠ 0) ∧ ∀ t ∈ U, MvPolynomial.eval t P ≠ 0 → ∀ b, ad D.L ℚ t *ᵥ b = 0 → b ∈ U ⊔ D.aux_sym_5619 U := by
  have aux_sym_1860 := (aux_sym_10256 D U y o).2.2.2.1
  have st : ∀ a ∈ U, ∀ b ∈ U ⊔ D.aux_sym_5619 U, ad D.L ℚ a *ᵥ b ∈ U := fun a h => (sup_le (c := U.comap (ad D.L ℚ a).mulVecLin) (o.2.1 a h)
    fun b k => show ad D.L ℚ a *ᵥ b ∈ U from (aux_iff_lem_1823.1 k a h).symm ▸ U.zero_mem :)
  obtain ⟨N, aux_sym_9054⟩ := (aux_sym_10256 D (U ⊔ D.aux_sym_5619 U) y ⟨o.1, fun a h b k => by
    obtain ⟨a, p, a', q, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨b, p', b', q', rfl⟩ := Submodule.mem_sup.1 k
    rw [aux_sym_5935, add_mulVec, mulVec_add (ad D.L ℚ a'), aux_eq_lem_10312 a' b, aux_iff_lem_1823.1 q b p', neg_zero, zero_add]
    exact Submodule.add_mem_sup (st a p _ k) (aux_sym_1860.2.1 _ q _ q'), fun a h => by
    obtain ⟨a, p, a', q, rfl⟩ := Submodule.mem_sup.1 h
    rw [aux_eq_lem_16176, mulVec_add, aux_eq_lem_6613]
    exact Submodule.add_mem_sup (o.2.2 a p) (aux_sym_1860.2.2 a' q)⟩).1
  obtain ⟨v, aux_sym_2167⟩ := aux_exists_lem_143 aux_sym_9054
  have z := fun b p q => aux_le_lem_10687 aux_sym_2167 (x := b) ⟨p, q⟩
  obtain ⟨aux_sym_3759, pj⟩ := aux_iff_lem_1277.1 aux_sym_2167
  replace st := fun a h b k => Submodule.mem_sup_left (T := D.aux_sym_5619 U) (st a h b k)
  rw [E.aux_sym_2561] at m
  generalize U ⊔ D.aux_sym_5619 U = W at *
  generalize aux_sym_2902.aux_sym_3395 v = π at pj
  have sp : ∀ a ∈ U, ∀ b ∈ aux_sym_1099 D W, ad D.L ℚ a *ᵥ b ∈ aux_sym_1099 D W := fun a h b k => aux_iff_lem_1116.2 fun w q =>
    (aux_eq_lem_8861 a b w).trans (neg_eq_zero.2 (aux_iff_lem_1116.1 k _ (st a h w q)))
  have e : ∀ b, ((N : ℚ) • (1 : aux_sym_5046 D.n ℚ) - π) *ᵥ b = (N : ℚ) • b - π *ᵥ b := fun b => by rw [sub_mulVec, smul_mulVec, one_mulVec]
  simp only [e] at pj
  obtain ⟨G, g1, g2⟩ : ∃ G : aux_sym_5046 D.n (MvPolynomial (Fin D.n) ℚ), (∀ i j, (G i j).totalDegree ≤ 1) ∧ ∀ a b,
      G.map (MvPolynomial.eval a) *ᵥ b = ad D.L ℚ a *ᵥ ((N : ℚ) • b - π *ᵥ b) + π *ᵥ b := by
    refine ⟨of fun i j => ∑ l, ((D.L.c l).map Int.cast * ((N : ℚ) • 1 - π) : aux_sym_5046 D.n ℚ) i j • .X l + .C (π i j), fun i j =>
      (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_finsetSum_le fun l _ =>
        (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X l).le) (by simp)), fun a b => ?_⟩
    rw [← e, mulVec_mulVec, ← add_mulVec, ad, Finset.sum_mul]
    exact congrArg (· *ᵥ b) (Matrix.ext fun i j => by simp [Matrix.sum_apply, mul_comm])
  have k : ∀ a, MvPolynomial.eval a G.det ≠ 0 ↔ ∀ b, ad D.L ℚ a *ᵥ ((N : ℚ) • b - π *ᵥ b) + π *ᵥ b = 0 → b = 0 := fun a => by
    rw [RingHom.map_det, Ne, ← exists_mulVec_eq_zero_iff]
    simp only [RingHom.mapMatrix_apply, g2, not_exists, not_and', not_not]
  refine ⟨G.det, ?_, m.imp fun a h => ⟨h.1, (k a).2 fun b q => ?_⟩, fun t h n b q => ?_⟩
  · rw [det_apply]
    exact MvPolynomial.totalDegree_finsetSum_le fun s _ => (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => g1 _ i).trans (by simp)))
  · have r : π *ᵥ b = 0 := z _ (pj b).1 (eq_neg_of_add_eq_zero_right q ▸ neg_mem (sp a h.1 _ (pj b).2))
    have s := (pj b).2
    rw [r, sub_zero] at q s
    exact (smul_eq_zero.1 (z _ (h.2 _ ((add_zero _).symm.trans q)) s)).resolve_left (Nat.cast_ne_zero.2 aux_sym_3759.ne')
  · have s := (pj b).2
    have r : ad D.L ℚ t *ᵥ _ = 0 := z _ (by
      rw [mulVec_sub, mulVec_smul, q, smul_zero, zero_sub]; exact neg_mem (st t h _ (pj b).1)) (sp t h _ s)
    have r' : π *ᵥ _ = 0 := z _ (pj _).1 (sub_sub_cancel ((N : ℚ) • _) (π *ᵥ _) ▸ sub_mem (Submodule.smul_mem _ _ s) (pj _).2)
    exact (iff_of_submodule_lem aux_sym_3759).1 (sub_eq_zero.1 ((k t).1 n _ (by rw [r', sub_zero, mulVec_smul, r, smul_zero, add_zero])) ▸ (pj b).1)
theorem aux_decl_55 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (o : D.aux_sym_5787 U x) {a : aux_sym_3583 D.n ℤ} (p : aux_sym_2902.AuxNs2409 D U a x) (aux_sym_5163 : D.aux_sym_5787 V x)
    (z : ∀ b, b ∈ V ↔ ad D.L ℚ (aux_sym_7755 a) *ᵥ b = 0) (h : V ≤ U ⊔ D.aux_sym_5619 U) : D.aux_sym_179 (D.aux_sym_5619 U) x = D.aux_sym_179 V x ∧ D.aux_sym_5355 (D.aux_sym_5619 U) x = D.aux_sym_5355 V x := by
  have aux_sym_1860 := (aux_sym_10256 D U x o).2.2.2.1
  have le : D.aux_sym_5619 U ≤ V := fun b m => (z b).2 (aux_iff_lem_1823.1 m _ p.1)
  obtain ⟨s, t⟩ := (aux_sym_5791 D _ x aux_sym_1860).2.1 V aux_sym_5163 fun w m => ⟨m.1, aux_sym_2070.2 le m.2⟩
  have k : D.aux_sym_5355 V x ≤ D.aux_sym_5355 (D.aux_sym_5619 U) x := Nat.div_le_div_right (Submodule.finrank_mono fun w m => ⟨by
    refine neg_mem_iff.1 (aux_eq_lem_12914 o.1 m.2 ▸ aux_sym_10238 aux_sym_1860.2.2 _ (aux_sym_10238 (fun b q => ?_) w m.1))
    obtain ⟨u, aux_sym_1323, v, aux_sym_1492, rfl⟩ := Submodule.mem_sup.1 (h q)
    rw [aux_eq_lem_16176, mulVec_add, p.2 u aux_sym_1323 (by
      rw [aux_eq_lem_10312, neg_eq_zero, ← z]; exact (add_mem_cancel_right (le aux_sym_1492)).1 q), zero_add]
    exact aux_sym_1860.2.2 v aux_sym_1492, m.2⟩)
  exact ⟨t k, le_antisymm s k⟩

theorem aux_lem_5967 (cn : aux_sym_10665.auxDef_10560) (aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_6849 : F.aux_sym_11004) (re : auxDef_12687) (aux_sym_2767 : auxDef_1901) (S : aux_sym_10109) :
    auxDef_1925 S := by
  intro aux_sym_5344 aux_sym_2030 el fx aux_sym_5862 D cr
  obtain ⟨w, r, z, Δ, E⟩ := aux_sym_240 aux_sym_5344 cr
  obtain ⟨c, PP, c0, re⟩ := re D
  choose C aux_sym_2767 using fun P => aux_sym_1650 (D := D) aux_sym_2767 P c0
  obtain ⟨c1, aux_sym_2030⟩ := aux_sym_2030 D
  obtain ⟨c2, el⟩ := el D
  obtain ⟨aux_sym_10146, fx⟩ := fx D.n 1
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => (aux_sym_9261 D.L ℤ p.1 p.2).natAbs
  obtain ⟨Y, hY, aux_sym_9633⟩ : ∃ Y : ℕ → ℕ, (∀ T, Y T = (PP.sup C * T ^ 2 + D.n + 2) ^ c1) ∧ aux_sym_207 Y := ⟨_, fun _ => rfl, by
    repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply aux_sym_207.add | apply aux_sym_207.mul | apply aux_sym_207.pow⟩
  obtain ⟨e, he⟩ := aux_sym_207.le (f := fun T => (Δ + D.n) ^ (4 * D.n) * (Δ + T * (3 * ((D.n * (Y T * (D.n * (s * Y T))) + 2) ^ c2) ^ 2) + 2) ^ aux_sym_10146)
    (by repeat' first | exact aux_sym_9633 | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply aux_sym_207.add | apply aux_sym_207.mul | apply aux_sym_207.pow)
  refine ⟨e, fun y U B M o de aux_sym_1372 M0 aux_sym_7414 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := aux_sym_298.aux_sym_9507.aux_lem_7335 hγ
  refine aux_lem_3410 cn aux_sym_6198 lv aux_sym_6849 hγ (aux_sym_10256 D U y o).2.2.2.1 ?_
  replace o := (aux_sym_122.aux_sym_79 lv aux_sym_6849 g o).1
  replace de := aux_sym_122.aux_lem_17073 g de
  replace aux_sym_1372 : aux_sym_6671.E.aux_sym_2561 D (U.map (aux_sym_5088 γ).mulVecLin) := aux_sym_1372.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : aux_sym_7426 ℚ γ *ᵥ aux_sym_7426 ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (aux_eq_lem_10532 γ).1, one_mulVec]
    rw [← aux_lem_18597 g, ← Submodule.map_sup]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (aux_eq_lem_10532 γ).2, ← mulVec_mulVec, aux_sym_10576.aux_sym_1028 (aux_eq_lem_13218 g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  rw [aux_lem_18597 g]
  generalize U.map (aux_sym_5088 γ).mulVecLin = U at o de aux_sym_1372
  generalize aux_sym_47 γ y = y at o hr
  obtain ⟨G, g1, g2, aux_sym_8244⟩ := gen aux_sym_10256 o aux_sym_1372
  obtain ⟨t, x, m, p, n, b⟩ := aux_sym_2030 U y _ _ G o (aux_sym_5562.mono (aux_sym_2767 P U y B hr o de).1 (Nat.mul_le_mul (Finset.le_sup hP)
    (Nat.pow_le_pow_left (Nat.le_add_right B M) 2))) g1 g2
  replace b : ∀ i, |t i| ≤ Y (B + M) := fun i => by rw [hY]; exact_mod_cast b i
  obtain ⟨δ, N, n1, aux_sym_6544, aux_sym_1186, -, aux_sym_9071⟩ := (el x m.1 t _ (aux_lem_313 p)).2 (aux_sym_2926 b fun i => aux_sym_2926 (fun j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b)
  obtain ⟨d, d1, d2⟩ := fx D w r z Δ N (M * (3 * N ^ 2)) 1 (fun _ => x) (fun _ _ => δ) le_rfl E (by have := aux_sym_1186.1; positivity)
    (dvd_mul_left _ _) (fun _ => ⟨m.1, fun _ => ⟨aux_sym_6544, aux_sym_1186, aux_eq_lem_2494 (fun b => (aux_sym_9071 b).2) (aux_lem_313 p)⟩⟩) (Function.injective_of_subsingleton _)
  have z : ∀ b, b ∈ aux_decl_816 (fun _ : Fin 1 => δ) ↔ _ := fun b => Iff.trans (by simp [aux_decl_816, sub_mulVec, sub_eq_zero]) (aux_sym_9071 b)
  obtain ⟨l1, aux_sym_1247⟩ := aux_decl_55 aux_sym_10256 aux_sym_5791 ((aux_sym_5791 D U y o).1 x m).1 p (aux_lem_4423 (d2 0).1) z fun b q => aux_sym_8244 _ p.1 n b ((z b).1 q)
  have k := (d2 0).2
  rw [aux_sym_4818, ← l1, ← aux_sym_1247] at k
  rw [Fin.sum_univ_one] at d1
  refine aux_lem_9834 (aux_sym_5862 D w r _ Δ M _ y x _ E M0 aux_sym_7414 (aux_sym_10256 D U y o).2.2.2.1 ⟨m.1, aux_sym_2070.2 (aux_le_lem_1761 le_rfl) m.2⟩
    (aux_lem_9834 k (dvd_mul_right _ _) d1)) dvd_rfl (le_trans ?_ (by
      exact_mod_cast he (B + M) (B + M : ℕ) (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)))
  have := Nat.le_add_left M B
  gcongr

end aux_sym_6671.aux_sym_2639.AuxNs3977
