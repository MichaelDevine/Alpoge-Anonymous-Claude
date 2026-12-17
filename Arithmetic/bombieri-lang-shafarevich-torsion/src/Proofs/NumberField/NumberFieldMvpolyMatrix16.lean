import Proofs.NumberField.NumberFieldPlaceMvpoly13
import Proofs.NumberField.NumberFieldPlaceMvpoly41

set_option autoImplicit false

noncomputable section
namespace AuxNs604.aux_sym_956
open NumberField Height MvPolynomial Module Filter aux_sym_5167.V aux_sym_5167.AuxNs395
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 aux_sym_6190 matrixDetDef_2)

theorem eventually_filter_of_mvpoly_lem_5 {σ : Type} (H : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, aux_sym_388 g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem aux_lem_33502 (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | aux_sym_388 e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_step_16576 : ∀ H : MvPolynomial σ ℤ, aux_sym_388 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩, Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, aux_sym_388 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e := fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' h_step_47210 h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_step_16576 H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_step_16576 H' h_step_47210 a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

theorem aux_lem_21751 (σ : Type) [Finite σ] (e : ℕ) : ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧
    ∀ (F : Type) [Field F] (x : σ → F), aux_sym_6190 e x → aeval x H = 0 := by
  classical
  refine ⟨∏ H ∈ (aux_lem_33502 σ e).toFinset.erase 0, H, Finset.prod_ne_zero_iff.2 fun H hH => Finset.ne_of_mem_erase hH,
    ?_⟩
  rintro F _ x ⟨H, h0, hb, hx⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h0, (Set.Finite.mem_toFinset _).2 hb⟩) hx

variable {m : ℕ}

def aux_sym_296 (m : ℕ) : Fin (m + 3) → MvPolynomial (Fin m ⊕ Empty) ℤ :=
  Fin.cons 0 (Fin.cons 0 (Fin.cons 1 fun k => X (.inl k)))

theorem aux_lem_16921 : aux_sym_296 m 0 = 0 := rfl
theorem aux_eq_zero_lem_643 : aux_sym_296 m 1 = 0 := rfl
theorem aux_eq_lem_6743 : aux_sym_296 m 2 = 1 := rfl
theorem aux_eq_lem_9517 (k : Fin m) : aux_sym_296 m (aux_decl_202 k) = X (.inl k) := rfl

theorem aux_lem_12401 {P : Fin (m + 3) → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h : ∀ k, P (aux_decl_202 k)) (j : Fin (m + 3)) :
    P j := Fin.cases h0 (Fin.cases h1 (Fin.cases h2 h)) j

theorem aux_lem_4091 : StrictMono (aux_decl_202 (m := m)) := fun _ _ h => by simpa [aux_decl_202] using h

theorem mvpoly_eq_lem_163 (s : Fin m) (j : Fin (m + 3)) :
    pderiv (.inl s) (aux_sym_296 m j) = if j = aux_decl_202 s then 1 else 0 := by
  have h2 : (2 : Fin (m + 3)) ≠ aux_decl_202 s := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_two] at this
    simp [aux_decl_202] at this
  have h0 : (0 : Fin (m + 3)) ≠ aux_decl_202 s := (Fin.succ_ne_zero s.succ.succ).symm
  induction j using aux_lem_12401 with
  | h0 => rw [if_neg h0, aux_lem_16921, map_zero]
  | h1 => rw [if_neg (aux_lt_lem_536 s).ne, aux_eq_zero_lem_643, map_zero]
  | h2 => rw [if_neg h2, aux_eq_lem_6743, pderiv_one]
  | h k =>
    rw [aux_eq_lem_9517]
    by_cases hk : k = s
    · rw [hk, pderiv_X_self, if_pos rfl]
    · rw [pderiv_X_of_ne (Sum.inl_injective.ne hk), if_neg (aux_lem_4091.injective.ne hk)]

def AuxNs336 (F : Type) [Field F] (s : Fin m) (q : Fin m × Fin (m + 3)) : F :=
  (if aux_decl_202 q.1 = aux_decl_202 s then 1 else 0) - if q.2 = aux_decl_202 s then 1 else 0

theorem prod_eq_lem_139 {F : Type} [Field F] (u : Fin m × Fin (m + 3) → F) (p : Fin m → Fin (m + 3))
    (hp : ∀ k, p k < aux_decl_202 k) : matrixDetDef_2 u (AuxNs336 F) (fun k => (k, p k)) = (∏ k, u (k, p k))⁻¹ := by
  rw [matrixDetDef_2, Matrix.det_of_upperTriangular, ← Finset.prod_inv_distrib]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Matrix.of_apply, AuxNs336, if_pos rfl, if_neg (hp k).ne, sub_zero, one_div]
  · intro s t h
    have h' : aux_decl_202 t < aux_decl_202 s := aux_lem_4091 h
    rw [Matrix.of_apply, AuxNs336, if_neg h'.ne, if_neg ((hp t).trans h').ne, sub_zero, zero_div]

theorem aux_lem_22927 {E : ℕ → ℕ} (hQ : AuxNs5905 E) (m : ℕ) : numberFieldPlaceMvpolyDef_30 m := by
  obtain ⟨g, ⟨hcard, hg⟩, hb, hb1⟩ := (((eventually_ge_atTop
    (Fintype.card (Fin m ⊕ Empty) + Fintype.card (Fin m × Fin (m + 3)))).and (eventually_ge_atTop (2 * m))).and
    ((eventually_all.2 fun q : Fin m × Fin (m + 3) => eventually_filter_of_mvpoly_lem_5 (aux_sym_296 m (aux_decl_202 q.1) - aux_sym_296 m q.2)).and
      (eventually_filter_of_mvpoly_lem_5 (1 : MvPolynomial (Fin m ⊕ Empty) ℤ)))).exists
  obtain ⟨H, h_step_8519, hH⟩ := aux_lem_21751 (Fin m) (E g)
  refine ⟨H, E g, h_step_8519, fun F _ _ z z0 aux_sym_7014 aux_sym_619 hz a b ha hb' => ?_⟩
  have aux_sym_2202 : ∀ j, aeval (Sum.elim (fun k => z (aux_decl_202 k)) fun e : Empty => e.elim) (aux_sym_296 m j) = z j := fun j => by
    induction j using aux_lem_12401 with
    | h0 => rw [z0, aux_lem_16921, map_zero]
    | h1 => rw [aux_sym_7014, aux_eq_zero_lem_643, map_zero]
    | h2 => rw [aux_sym_619, aux_eq_lem_6743, map_one]
    | h k => rw [aux_eq_lem_9517, aeval_X, Sum.elim_inl]
  have hQ' := hQ g (Fin m) Empty (Fin m × Fin (m + 3)) (fun e => e.elim)
    (fun q => aux_sym_296 m (aux_decl_202 q.1) - aux_sym_296 m q.2) (fun _ => 1) hcard (fun e => e.elim) (fun q => ⟨hb q, hb1⟩)
    F (Sum.elim (fun k => z (aux_decl_202 k)) fun e => e.elim)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim) (fun q => z (aux_decl_202 q.1) - z q.2) (AuxNs336 F)
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun q => by simp [aux_sym_2202])
    (fun s q => by simp [AuxNs336, Fintype.sum_sum_type, mvpoly_eq_lem_163, apply_ite (aeval _)])
  have h_step_6214 := fun v => prod_eq_lem_139 (fun q => z (aux_decl_202 q.1) - z q.2) (a v) fun k => (ha v k).1
  have h_step_29992 := fun w => prod_eq_lem_139 (fun q => z (aux_decl_202 q.1) - z q.2) (b w) fun k => (hb' w k).1
  have h := hQ'.resolve_left (fun h => hz (hH F _ h)) (fun v k => (k, a v k)) (fun w k => (k, b w k))
    (fun v => by rw [h_step_6214]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (ha v k).2))
    (fun w => by rw [h_step_29992]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hb' w k).2))
  simp only [aux_sym_5267, h_step_6214, h_step_29992, Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] at h
  have hε : 1 / ((g : ℝ) + 1) ≤ 1 / (2 * m + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hg)
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add
    (mul_le_mul_of_nonneg_right hε (Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _)) le_rfl))
  rw [placeIdealLogDef_4]
  congr!

end AuxNs604.aux_sym_956
