import Proofs.MvPolynomial.MvpolyPolyMatrixIff4
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)

def aux_sym_7951 {d : Type} (n : ℕ) (φ : (d → ℂ) → ℂ) : Prop :=
  ∃ G : MvPolynomial d ℂ, G.totalDegree ≤ n ∧ ∀ o, φ o = eval o G
section
variable {d : Type} {m n : ℕ} {φ ψ : (d → ℂ) → ℂ}
theorem aux_sym_7951.mono (h : aux_sym_7951 m φ) (hmn : m ≤ n) : aux_sym_7951 n φ := let ⟨G, h1, h2⟩ := h; ⟨G, h1.trans hmn, h2⟩
theorem aux_sym_7951.const (c : ℂ) : aux_sym_7951 n (fun _ : d → ℂ => c) := ⟨.C c, by simp, by simp⟩
theorem aux_sym_7951.aux_sym_271 (j : d) : aux_sym_7951 1 (fun o : d → ℂ => o j) := ⟨.X j, by simp, by simp⟩
theorem aux_sym_7951.add (h : aux_sym_7951 n φ) (h' : aux_sym_7951 n ψ) : aux_sym_7951 n fun o => φ o + ψ o :=
  let ⟨G, h1, h2⟩ := h; let ⟨G', h3, h4⟩ := h'
  ⟨G + G', (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h3), fun o => by simp [h2, h4]⟩
theorem aux_sym_7951.mul (h : aux_sym_7951 m φ) (h' : aux_sym_7951 n ψ) : aux_sym_7951 (m + n) fun o => φ o * ψ o :=
  let ⟨G, h1, h2⟩ := h; let ⟨G', h3, h4⟩ := h'
  ⟨G * G', (MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 h3), fun o => by simp [h2, h4]⟩
theorem aux_sym_7951.smul (c : ℂ) (h : aux_sym_7951 n φ) : aux_sym_7951 n fun o => c * φ o := by
  simpa using (aux_sym_7951.const (n := 0) c).mul h
theorem aux_sym_7951.congr (h : aux_sym_7951 n φ) (e : ∀ o, ψ o = φ o) : aux_sym_7951 n ψ := by rwa [funext e]
theorem aux_sym_7951.aux_sym_39 {ι : Type} (s : Finset ι) {f : ι → (d → ℂ) → ℂ} (h : ∀ i ∈ s, aux_sym_7951 n (f i)) :
    aux_sym_7951 n fun o => ∑ i ∈ s, f i o := by
  induction s using Finset.cons_induction with
  | empty => simpa using aux_sym_7951.const 0
  | cons a s ha ih =>
    simpa only [Finset.sum_cons] using
      (h a (Finset.mem_cons_self _ _)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
theorem aux_sym_7951.aux_decl_100 {ι : Type} (s : Finset ι) {f : ι → (d → ℂ) → ℂ} (h : ∀ i ∈ s, aux_sym_7951 n (f i)) :
    aux_sym_7951 (s.card * n) fun o => ∏ i ∈ s, f i o := by
  induction s using Finset.cons_induction with
  | empty => simpa using aux_sym_7951.const 1
  | cons a s ha ih =>
    simpa only [Finset.prod_cons, Finset.card_cons, Nat.succ_mul, add_comm] using
      (h a (Finset.mem_cons_self _ _)).mul (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
end

theorem coeff_lem_46 {d : Type} (h : MvPolynomial d ℂ) (b : d → ℂ) : ∀ i, aux_sym_7951 i fun o => (mvpolyPolyComplexDef_42 h b o).coeff i := by
  induction h using MvPolynomial.induction_on with
  | C a => exact fun i => (aux_sym_7951.const ((Polynomial.C a).coeff i)).congr fun o => by simp [mvpolyPolyComplexDef_42]
  | add p q hp hq => exact fun i => ((hp i).add (hq i)).congr fun o => by simp [mvpolyPolyComplexDef_42]
  | mul_X p j hp =>
    have e : ∀ o, mvpolyPolyComplexDef_42 (p * .X j) b o =
        Polynomial.C (b j) * mvpolyPolyComplexDef_42 p b o + Polynomial.C (o j) * (mvpolyPolyComplexDef_42 p b o * Polynomial.X) := fun o => by
      simp only [mvpolyPolyComplexDef_42, map_mul, MvPolynomial.aeval_X]; ring
    rintro (_ | i)
    · exact ((hp 0).smul (b j)).congr fun o => by simp [e]
    · refine (((hp (i + 1)).smul (b j)).add ((hp i).mul (aux_sym_7951.aux_sym_271 j))).congr fun o => ?_
      rw [e, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, mul_comm (o j)]

def aux_decl_383 (s : Multiset ℂ) (k : ℕ) : ℂ := (s.map fun t => t⁻¹ ^ k).sum

theorem aux_sym_962 (s : Multiset ℂ) (hs : ∀ t ∈ s, t ≠ 0) :
    (((s.map fun t => Polynomial.X - Polynomial.C t).prod : Polynomial ℂ) : PowerSeries ℂ) *
      PowerSeries.mk (fun j => aux_decl_383 s (j + 1)) =
    -((Polynomial.derivative (s.map fun t => Polynomial.X - Polynomial.C t).prod : Polynomial ℂ) : PowerSeries ℂ) := by
  induction s using Multiset.induction_on with
  | empty => ext j; simp [aux_decl_383]
  | cons a s ih =>
    have a0 : a ≠ 0 := hs a (Multiset.mem_cons_self _ _)
    have e1 : PowerSeries.mk (fun j => aux_decl_383 (a ::ₘ s) (j + 1)) =
        PowerSeries.mk (fun j => a⁻¹ ^ (j + 1)) + PowerSeries.mk (fun j => aux_decl_383 s (j + 1)) := by
      ext j; simp [aux_decl_383]
    have e2 : (PowerSeries.X - PowerSeries.C a) * PowerSeries.mk (fun j => a⁻¹ ^ (j + 1)) = -1 := by
      ext j
      rcases j with _ | j
      · simp [sub_mul, a0]
      · rw [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
          PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j), pow_succ' a⁻¹ (j + 1),
          mul_inv_cancel_left₀ a0, sub_self, neg_zero]
    have ih' := ih fun t ht => hs t (Multiset.mem_cons_of_mem ht)
    rw [e1, Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul]
    generalize (s.map fun t => Polynomial.X - Polynomial.C t).prod = G at ih' ⊢
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C,
      map_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
    linear_combination (G : PowerSeries ℂ) * e2 + (PowerSeries.X - PowerSeries.C a) * ih'

theorem finset_coeff_eq_of_poly_lem_4 (f : Polynomial ℂ) (hf : f.coeff 0 ≠ 0) (k : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, f.coeff p.1 * aux_decl_383 f.roots (p.2 + 1) = -(f.coeff (k + 1) * (k + 1)) := by
  have h1 := aux_sym_962 f.roots fun t ht e => hf (by
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact Polynomial.isRoot_of_mem_roots (e ▸ ht))
  have h2 := (IsAlgClosed.splits f).eq_prod_roots
  have h3 : (f : PowerSeries ℂ) * PowerSeries.mk (fun j => aux_decl_383 f.roots (j + 1)) =
      -((Polynomial.derivative f : Polynomial ℂ) : PowerSeries ℂ) := by
    generalize (f.roots.map fun t => Polynomial.X - Polynomial.C t).prod = G at h1 h2
    generalize PowerSeries.mk (fun j => aux_decl_383 f.roots (j + 1)) = Q at h1 ⊢
    generalize f.leadingCoeff = a at h2
    rw [h2, Polynomial.derivative_C_mul, Polynomial.coe_mul, Polynomial.coe_mul, mul_assoc, h1, mul_neg]
  have h4 := congrArg (PowerSeries.coeff k) h3
  simpa [PowerSeries.coeff_mul, Polynomial.coeff_derivative] using h4

theorem of_mvpoly_complex_lem_39 {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (k : ℕ) :
    aux_sym_7951 (k + 1) fun o => aux_decl_383 (mvpolyPolyComplexDef_42 h b o).roots (k + 1) := by
  have c0 : ∀ o, (mvpolyPolyComplexDef_42 h b o).coeff 0 = eval b h := fun o => by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_eq_of_mvpoly_complex_lem_25, zero_smul, add_zero]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hk : (0, k) ∈ Finset.HasAntidiagonal.antidiagonal k := by simp
    refine ((((coeff_lem_46 h b (k + 1)).smul (k + 1)).add (aux_sym_7951.aux_sym_39 ((Finset.HasAntidiagonal.antidiagonal k).erase (0, k))
      (f := fun p o => (mvpolyPolyComplexDef_42 h b o).coeff p.1 * aux_decl_383 (mvpolyPolyComplexDef_42 h b o).roots (p.2 + 1)) fun p hp => ?_)).smul
      (-(eval b h)⁻¹)).congr fun o => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at h2
      have h3 : p.2 < k := by
        by_contra hc
        exact h1 (Prod.ext (by simp only; omega) (by simp only; omega))
      exact ((coeff_lem_46 h b p.1).mul (ih p.2 h3)).mono (by omega)
    · have := finset_coeff_eq_of_poly_lem_4 (mvpolyPolyComplexDef_42 h b o) (by rwa [c0]) k
      rw [← Finset.add_sum_erase _ _ hk, c0] at this
      field_simp
      linear_combination this

def matrixComplexMultisetDef_2 (s : Multiset ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := of fun i j => aux_decl_383 s (i + j + 1)

theorem of_complex_multiset_lem_2 (s : Multiset ℂ) (n : ℕ) {ι : Type} [Fintype ι] (e : ι ≃ s.toFinset) : matrixComplexMultisetDef_2 s n =
    (of fun (i : Fin n) (t : ι) => (e t).1⁻¹ ^ (i : ℕ) * (s.count (e t).1 * (e t).1⁻¹)) *
      of fun (t : ι) (j : Fin n) => (e t).1⁻¹ ^ (j : ℕ) := by
  ext i j
  simp only [matrixComplexMultisetDef_2, aux_decl_383, of_apply, mul_apply, Finset.sum_multiset_map_count]
  rw [← Finset.sum_coe_sort, ← e.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [nsmul_eq_mul]; ring

theorem card_le_of_det_complex_lem (s : Multiset ℂ) (n : ℕ) (h : (matrixComplexMultisetDef_2 s n).det ≠ 0) : n ≤ s.toFinset.card := by
  have h1 := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit h))
  rw [of_complex_multiset_lem_2 s n (Equiv.refl _)] at h1
  have h2 := h1.symm.le.trans ((rank_mul_le_right _ _).trans (rank_le_card_height _))
  rwa [Fintype.card_fin, Fintype.card_coe] at h2

theorem det_card_ne_zero_of_complex_lem (s : Multiset ℂ) (hs : ∀ t ∈ s, t ≠ 0) : (matrixComplexMultisetDef_2 s s.toFinset.card).det ≠ 0 := by
  let e := s.toFinset.equivFin.symm
  have aux_sym_6589 : (vandermonde fun t => (e t).1⁻¹).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.2 fun t t' h => e.injective (Subtype.ext (inv_injective h))
  rw [of_complex_multiset_lem_2 s _ e, det_mul]
  refine mul_ne_zero ?_ aux_sym_6589
  have : (of fun (i t : Fin s.toFinset.card) => (e t).1⁻¹ ^ (i : ℕ) * (s.count (e t).1 * (e t).1⁻¹)) =
      (vandermonde fun t => (e t).1⁻¹)ᵀ * diagonal fun t => (s.count (e t).1 * (e t).1⁻¹ : ℂ) := by
    ext i t; simp [mul_diagonal, vandermonde]
  rw [this, det_mul, det_transpose, det_diagonal]
  refine mul_ne_zero aux_sym_6589 (Finset.prod_ne_zero_iff.2 fun t _ => ?_)
  have hm := Multiset.mem_toFinset.1 (e t).2
  exact mul_ne_zero (Nat.cast_ne_zero.2 (Multiset.count_ne_zero.2 hm)) (inv_ne_zero (hs _ hm))

theorem aux_lem_13563 : auxDef_11107 := by
  intro d _ h b hb
  have hcard : ∀ o, (aux_sym_1389 h b o).ncard = (mvpolyPolyComplexDef_42 h b o).roots.toFinset.card := fun o => by
    rw [complex_eq_of_mvpoly_eval_lem_4 hb, Set.ncard_coe_finset]
  have hle : ∀ o, (aux_sym_1389 h b o).ncard ≤ h.totalDegree := fun o => by
    rw [hcard]
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
    have := MvPolynomial.aeval_natDegree_le (n := 1) h le_rfl
      (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (o i)) fun i => by compute_degree
    rwa [mul_one] at this
  refine ⟨fun o => ⟨of_mvpoly_complex_lem_76 hb o, hle o⟩, ?_⟩
  have aux_sym_7917 : BddAbove (Set.range fun o => (aux_sym_1389 h b o).ncard) := ⟨_, by rintro _ ⟨o, rfl⟩; exact hle o⟩
  obtain ⟨h_step_41578, h_step_48948⟩ := Nat.sSup_mem (Set.range_nonempty _) aux_sym_7917
  have hmax : ∀ o, (aux_sym_1389 h b o).ncard ≤ (aux_sym_1389 h b h_step_41578).ncard := fun o =>
    (le_csSup aux_sym_7917 ⟨o, rfl⟩).trans (le_of_eq h_step_48948.symm)
  have hn := hle h_step_41578
  rw [hcard h_step_41578] at hmax hn
  have aux_sym_8036 := det_card_ne_zero_of_complex_lem (mvpolyPolyComplexDef_42 h b h_step_41578).roots fun t ht e => hb (by
    have := Polynomial.isRoot_of_mem_roots ht
    rwa [Polynomial.IsRoot, eval_eq_of_mvpoly_complex_lem_25, e, zero_smul, add_zero] at this)
  generalize (mvpolyPolyComplexDef_42 h b h_step_41578).roots.toFinset.card = n at hmax hn aux_sym_8036
  have hp : aux_sym_7951 (n * (2 * n)) fun o => (matrixComplexMultisetDef_2 (mvpolyPolyComplexDef_42 h b o).roots n).det := by
    refine (aux_sym_7951.aux_sym_39 Finset.univ (f := fun (σ : Equiv.Perm (Fin n)) o =>
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, matrixComplexMultisetDef_2 (mvpolyPolyComplexDef_42 h b o).roots n (σ i) i) fun σ _ => aux_sym_7951.smul _ ?_).congr
      fun o => det_apply' _
    have := aux_sym_7951.aux_decl_100 (n := 2 * n) Finset.univ (f := fun i o => matrixComplexMultisetDef_2 (mvpolyPolyComplexDef_42 h b o).roots n (σ i) i) fun i _ =>
      (of_mvpoly_complex_lem_39 hb (σ i + i)).mono (by have := (σ i).2; have := i.2; omega)
    simpa using this
  obtain ⟨D, h1, h2⟩ := hp
  refine ⟨D, ?_, h1.trans (by nlinarith), fun o ho o' => ?_⟩
  · rintro rfl
    exact aux_sym_8036 (by simpa using h2 h_step_41578)
  · rw [hcard o]
    exact (hmax o').trans (card_le_of_det_complex_lem _ _ (by rwa [← h2 o] at ho))

end aux_sym_9078.aux_sym_6091
