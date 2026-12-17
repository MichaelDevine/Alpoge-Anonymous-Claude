import Proofs.Matrix.MatrixDetComplexEq28
import Proofs.Finset.ExpFinsetCardEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.P
open aux_sym_9078 Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
variable {g : ℕ}

theorem complex_deriv_lem_34 {ν : Type} [Fintype ν] {φ : ν → complexDef_360 g → ℂ} {b b' : ℕ} {X : complexDef_360 g → complexDef_360 g} {f : complexDef_360 g → ℂ} (op : IsOpen (aux_sym_6687 g))
    (aux_sym_5420 : ∀ a, AnalyticOnNhd ℂ (φ a) (aux_sym_6687 g)) (hX : ∀ a, aux_sym_360 φ b' fun v => fderiv ℂ (φ a) v (X v)) (h : aux_sym_360 φ b f) :
    AnalyticOnNhd ℂ f (aux_sym_6687 g) ∧ aux_sym_360 φ (b + b') fun v => fderiv ℂ f v (X v) := by
  classical
  obtain ⟨P, h1, h2⟩ := h
  have k : ∀ (Q : MvPolynomial ν ℂ), ∀ v ∈ aux_sym_6687 g, AuxNs242 v (X v) (fun u => MvPolynomial.eval (fun a => φ a u) Q)
      (∑ a, MvPolynomial.eval (fun a => φ a v) (MvPolynomial.pderiv a Q) * fderiv ℂ (φ a) v (X v)) := by
    intro Q v aux_sym_6589
    induction Q using MvPolynomial.induction_on with
    | C z => simpa using AuxNs242.const z
    | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.add hq
    | mul_X p a hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      refine (hp.mul ⟨aux_sym_5420 a v aux_sym_6589, rfl⟩).eq ?_
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul,
        Finset.sum_add_distrib, Pi.single_apply, apply_ite (MvPolynomial.eval _), map_one, map_zero, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
      rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
  have k' := fun v aux_sym_6589 => (k P v aux_sym_6589).congr (h := f) (mem_of_superset (op.mem_nhds aux_sym_6589) fun u hu => (h2 u hu).symm)
  refine ⟨fun v aux_sym_6589 => (k' v aux_sym_6589).1, (aux_sym_360.aux_sym_39 Finset.univ fun a => aux_sym_360.mul ⟨MvPolynomial.pderiv a P, ?_, fun _ _ => rfl⟩ (hX a)).congr
    fun v aux_sym_6589 => (k' v aux_sym_6589).2⟩
  refine le_trans ?_ h1
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl]
  exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _

theorem aux_lem_6071 : auxDef_2619 := by
  intro aux_sym_7527 aux_sym_4847 aux_sym_1508 alg g M b aux_sym_1573
  classical
  have hM : aux_sym_5128 g M := ⟨aux_sym_1573.low, dvd_trans ⟨16, rfl⟩ aux_sym_1573.dvd⟩
  obtain ⟨e1, e2, aux_sym_7858⟩ := aux_sym_4847 g M hM
  obtain ⟨aux_sym_5420, d⟩ := aux_sym_1508 g M hM
  have op : IsOpen (aux_sym_6687 g) := (aux_sym_7527 g).2.2.2.2.1
  have aux_sym_8675 := aux_sym_1573.aux_sym_7269
  have gb := aux_sym_1573.aux_sym_1786
  set N := Fintype.card (aux_sym_6959 g)
  have hN : N ≤ g * g := by simpa using Fintype.card_subtype_le fun p : Fin g × Fin g => p.1 ≤ p.2
  have h_step_16038 : N * 200 ≤ b := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (g + g + 8) ≤ aux_sym_8248 2 (g + 8) := Nat.pow_le_pow_right two_pos (by
      show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (aux_le_lem_2757 (show 2 ≤ 3 by norm_num) (g + 8)).trans (aux_sym_1573.low.trans aux_sym_1573.le.1)
    rw [pow_add, pow_add] at h2
    nlinarith
  have aux_sym_5404 : ∀ {a}, a ≤ b * 9 → a ≤ E 2 b := fun h => up (aux_sym_10407 aux_sym_8675 (((Le.aux_decl_256 le_rfl).mul Le.aux_sym_373).aux_sym_224 h))
  have aux_sym_3389 : 65536 ≤ b := aux_sym_8675
  let φ : Option (aux_sym_3759 g M) → complexDef_360 g → ℂ := fun o => o.elim (fun v => (aux_sym_6141 M v).det⁻¹) (aux_sym_4184 M)
  have aux_sym_1009 : ∀ {k f}, aux_sym_360 (aux_sym_4184 M) k f → aux_sym_360 φ k f := fun h => h.rename some fun _ => rfl
  have pd : aux_sym_360 (aux_sym_4184 M) (N * 200) fun v => (aux_sym_6141 M v).det := aux_sym_360.det fun p k => (d p).2.1 k
  have aux_sym_10766 : ∀ v ∈ aux_sym_6687 g, (aux_sym_6141 M v).det ≠ 0 := fun v aux_sym_6589 => (aux_sym_7858 v aux_sym_6589).2.2.1
  have aux_sym_6695 : ∀ k p, aux_sym_360 φ (1 + N * 200) fun v => (aux_sym_6141 M v)⁻¹ k p := fun k p =>
    ((aux_sym_360.aux_sym_353 (φ := φ) none).mul (aux_sym_1009 (aux_sym_360.det (A := fun v => (aux_sym_6141 M v).updateRow p (Pi.single k 1)) fun i j => by
      simp only [updateRow_apply]; split_ifs
      exacts [aux_sym_360.const _, (d i).2.1 j]))).congr fun v _ => aux_lem_13348 _ k p
  let δ : aux_sym_6959 g → complexDef_360 g → complexDef_360 g := fun k v => ∑ p, (aux_sym_6141 M v)⁻¹ k p • aux_sym_7814 M p v
  have fd : ∀ (f : complexDef_360 g → ℂ) k v, fderiv ℂ f v (δ k v) = ∑ p, (aux_sym_6141 M v)⁻¹ k p * fderiv ℂ f v (aux_sym_7814 M p v) := fun f k v => by
    simp only [δ, map_sum, map_smul, smul_eq_mul]
  have ad := (complex_deriv_lem_34 (X := 0) (b' := 0) op aux_sym_5420 (fun a => (aux_sym_360.const 0).congr fun _ _ => by simp) pd).1
  choose Ω h_step_28977 h_step_54887 using fun p => (d p).2.2
  refine ⟨Option (aux_sym_3759 g M), inferInstance, φ, aux_sym_18 M, δ, aux_sym_4202 M, fun v => (aux_sym_8380 M v)⁻¹, ?_, ?_, e1, fun k v aux_sym_6589 => ?_,
    fun a k => ?_, fun k => ⟨fun v => ∑ p, (aux_sym_6141 M v)⁻¹ k p • Ω p v, fun i j => ?_, fun v aux_sym_6589 i j => ?_⟩, fun v aux_sym_6589 => ?_,
    fun i j v aux_sym_6589 => ?_, ?_, fun c => ⟨some (.inl c), fun v aux_sym_6589 => ⟨inv_ne_zero (aux_ne_zero_lem_332 aux_sym_4847 hM aux_sym_6589 0), ?_⟩⟩⟩
  · have hm : M ^ (g + g) ≤ b := by rw [← two_mul]; exact aux_sym_1573.le.2
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine up (aux_sym_10407 aux_sym_8675 ?_)
    repeat' first | exact Le.aux_decl_256 hm | exact Le.aux_decl_256 gb | (apply Le.aux_lem_283; decide) | apply Le.add | apply Le.mul
  · rintro (_ | a)
    exacts [fun v aux_sym_6589 => (ad v aux_sym_6589).fun_inv (aux_sym_10766 v aux_sym_6589), aux_sym_5420 a]
  · funext k'
    have := congrFun (congrFun (nonsing_inv_mul _ (aux_sym_10766 v aux_sym_6589).isUnit) k) k'
    rw [Matrix.one_apply] at this
    rw [Pi.single_apply, if_congr eq_comm rfl rfl, ← this, Matrix.mul_apply]
    simp only [δ, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  · have : ∀ p, aux_sym_360 φ (N * 200 + 200 + 2) fun v => fderiv ℂ (φ a) v (aux_sym_7814 M p v) := fun p => by
      rcases a with _ | a
      · refine (((aux_sym_1009 (complex_deriv_lem_34 op aux_sym_5420 (d p).1 pd).2).mul ((aux_sym_360.aux_sym_353 none).mul (aux_sym_360.aux_sym_353 none))).aux_sym_191).congr fun v aux_sym_6589 => ?_
        exact (AuxNs242.comp ⟨ad v aux_sym_6589, rfl⟩ (analyticAt_inv (aux_sym_10766 v aux_sym_6589)) (hasDerivAt_inv (aux_sym_10766 v aux_sym_6589))).2.trans (by
          simp only [φ, Option.elim]; ring)
      · exact (aux_sym_1009 ((d p).1 a)).mono (by omega)
    exact ((aux_sym_360.aux_sym_39 Finset.univ fun p => (aux_sym_6695 k p).mul (this p)).mono (aux_sym_5404 (by omega))).congr fun v _ => fd _ k v
  · exact ((aux_sym_360.aux_sym_39 Finset.univ fun p => (aux_sym_6695 k p).mul (aux_sym_1009 (h_step_28977 p i j))).mono (aux_sym_5404 (by omega))).congr fun v _ => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [fd, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [h_step_54887 p v aux_sym_6589, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · have aux_sym_6050 := (aux_sym_7858 v aux_sym_6589).2.1
    have h2 := mul_nonsing_inv _ aux_sym_6050.isUnit
    have h3 : (aux_sym_5487 M v)⁻¹ᵀ * (aux_sym_5487 M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have hm : (aux_decl_370 M v)ᵀ = aux_decl_370 M v := by ext i j; simp [aux_decl_370, mul_comm]
    refine ⟨SymplecticGroup.mem_iff'.1 (mul_mem (mul_mem ?_ ?_) ?_), ?_, ?_⟩
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, aux_lem_21318]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, hm]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, h2, h3]
    · simp [aux_sym_4202, fromBlocks_multiply]
    · simpa [aux_sym_4202, fromBlocks_multiply] using aux_sym_6050
  · obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := e2 i j v aux_sym_6589
    have : (4 : ℝ) ≤ E 2 b := by exact_mod_cast aux_sym_5404 (a := 4) (by omega)
    exact ⟨aux_sym_5336, aux_sym_5555.trans this, fun Δ => (aux_sym_3657 Δ).trans
      (mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity))⟩
  · rintro (_ | a)
    · obtain ⟨P, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := alg g M b aux_sym_1573 _ _ (aux_sym_360.const 1) (pd.mono h_step_16038) aux_sym_10766
      exact ⟨P, aux_sym_5336, up aux_sym_5555, fun v aux_sym_6589 => by have := aux_sym_3657 v aux_sym_6589; simp only [one_div] at this; exact this⟩
    · obtain ⟨P, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := alg g M b aux_sym_1573 _ _ ((aux_sym_360.aux_sym_353 a).mono (by omega)) (aux_sym_360.const 1) fun _ _ => one_ne_zero
      exact ⟨P, aux_sym_5336, up aux_sym_5555, fun v aux_sym_6589 => by have := aux_sym_3657 v aux_sym_6589; simp only [div_one] at this; exact this⟩
  · rw [← ((aux_sym_7527 g).2.2.2.2.2.2.2 M c v).2.1, mul_comm]; rfl

end aux_sym_3620.P
