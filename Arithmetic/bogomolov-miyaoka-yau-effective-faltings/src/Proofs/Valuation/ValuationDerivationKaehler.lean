import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs5936

open aux_sym_5167.V.aux_sym_956

variable {L K : Type} [Field L] [Field K] [Algebra L K]

variable (L) in
def aux_decl_102 (x : K) : Ω[K⁄L] := x⁻¹ • KaehlerDifferential.D L K x

lemma aux_lem_26123 : aux_decl_102 L (1 : K) = 0 := by
  simp [aux_decl_102]

lemma aux_eq_zero_lem_1812 : aux_decl_102 L (0 : K) = 0 := by
  simp [aux_decl_102]

lemma aux_lem_21298 {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : aux_decl_102 L (a * b) = aux_decl_102 L a + aux_decl_102 L b := by
  simp only [aux_decl_102, Derivation.leibniz, smul_add, smul_smul, mul_inv]
  rw [show a⁻¹ * b⁻¹ * a = b⁻¹ by rw [mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha, mul_one],
    show a⁻¹ * b⁻¹ * b = a⁻¹ by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one], add_comm]

lemma aux_eq_lem_2232 {a : K} (ha : a ≠ 0) : aux_decl_102 L a⁻¹ = -aux_decl_102 L a := by
  have h := aux_lem_21298 (L := L) ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, aux_lem_26123] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma aux_eq_lem_699 {a : K} (ha : a ≠ 0) (n : ℕ) : aux_decl_102 L (a ^ n) = (n : K) • aux_decl_102 L a := by
  induction n with
  | zero => simp [aux_lem_26123]
  | succ n ih =>
    rw [pow_succ, aux_lem_21298 (pow_ne_zero n ha) ha, ih, Nat.cast_succ, add_smul, one_smul]

lemma aux_eq_lem_15378 {a : K} (ha : a ≠ 0) (j : ℤ) : aux_decl_102 L (a ^ j) = (j : K) • aux_decl_102 L a := by
  rcases j with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    exact aux_eq_lem_699 ha n
  · rw [zpow_negSucc, aux_eq_lem_2232 (pow_ne_zero _ ha), aux_eq_lem_699 ha, Int.cast_negSucc, neg_smul]

lemma aux_eq_lem_14772 {O : ValuationSubring K} {π y : K} (h : auxDef_131 O π) (hy : y ≠ 0) :
    ∃ (j : ℤ) (w : K), O.valuation w = 1 ∧ aux_decl_102 L y = (j : K) • aux_decl_102 L π + aux_decl_102 L w := by
  obtain ⟨hu, hd⟩ := h
  have hπ : π ≠ 0 := hu.1
  obtain ⟨j, hj⟩ := hd y hy
  have h_step_13236 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ
  have h_step_33821 : π ^ j ≠ 0 := zpow_ne_zero j hπ
  refine ⟨j, y * (π ^ j)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv₀, map_zpow₀, hj, mul_inv_cancel₀ (zpow_ne_zero j h_step_13236)]
  · have hw : y * (π ^ j)⁻¹ ≠ 0 := mul_ne_zero hy (inv_ne_zero h_step_33821)
    have hyw : y = π ^ j * (y * (π ^ j)⁻¹) := by
      rw [mul_left_comm, mul_inv_cancel₀ h_step_33821, mul_one]
    conv_lhs => rw [hyw]
    rw [aux_lem_21298 h_step_33821 hw, aux_eq_lem_15378 hπ]

variable (L) in
def lam (n : ℕ) (v : Fin n → K) : ExteriorAlgebra K Ω[K⁄L] :=
  ExteriorAlgebra.ιMulti K n fun i => aux_decl_102 L (v i)

lemma aux_eq_lem_11940 (n : ℕ) (v : Fin (n + 1) → K) :
    lam L (n + 1) v = ExteriorAlgebra.ι K (aux_decl_102 L (v 0)) * lam L n (fun i => v i.succ) := by
  rw [lam, ExteriorAlgebra.ιMulti_succ_apply]
  rfl

lemma prod_lem_36 (n : ℕ) (c : K) (y : Fin n → K) :
    (((c / ∏ i, y i) • wedgeD_2 L n y : ⋀[K]^n Ω[K⁄L]) : ExteriorAlgebra K Ω[K⁄L]) =
      c • lam L n y := by
  rw [Submodule.coe_smul, wedgeD_2, exteriorPower.ιMulti_apply_coe, lam, div_eq_mul_inv,
    ← Finset.prod_inv_distrib, mul_smul]
  congr 1
  simp only [aux_decl_102]
  rw [AlternatingMap.map_smul_univ]

variable (L) in
def AuxStruct242 (O O' : ValuationSubring K) (π : K) (n : ℕ) (x : ExteriorAlgebra K Ω[K⁄L]) : Prop :=
  ∃ (t t' : ℕ) (g : Fin t → K) (u : Fin t → Fin n → K) (g' : Fin t' → K)
    (u' : Fin t' → Fin (n + 1) → K), (∀ a, g a ∈ O' ∧ ∀ i, O.valuation (u a i) = 1) ∧
    (∀ a, g' a ∈ O' ∧ ∀ i, O.valuation (u' a i) = 1) ∧
    x = ∑ a, g a • (ExteriorAlgebra.ι K (aux_decl_102 L π) * lam L n (u a)) + ∑ a, g' a • lam L (n + 1) (u' a)

variable {O O' : ValuationSubring K} {π : K} {n : ℕ}

lemma aux_sym_9410 : AuxStruct242 L O O' π n 0 :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, by simp⟩

lemma aux_sym_9039 {x y : ExteriorAlgebra K Ω[K⁄L]} (hx : AuxStruct242 L O O' π n x) (hy : AuxStruct242 L O O' π n y) :
    AuxStruct242 L O O' π n (x + y) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  obtain ⟨s, s', f, v, f', v', aux_sym_5336, aux_sym_5555, rfl⟩ := hy
  refine ⟨t + s, t' + s', Fin.append g f, Fin.append u v, Fin.append g' f', Fin.append u' v',
    ?_, ?_, ?_⟩
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa using h1 a
    · simpa using aux_sym_5336 a
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa using h2 a
    · simpa using aux_sym_5555 a
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    abel

lemma aux_lem_14720 {c : K} (hc : c ∈ O') {x : ExteriorAlgebra K Ω[K⁄L]} (hx : AuxStruct242 L O O' π n x) :
    AuxStruct242 L O O' π n (c • x) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  refine ⟨t, t', fun a => c * g a, u, fun a => c * g' a, u',
    fun a => ⟨mul_mem hc (h1 a).1, (h1 a).2⟩, fun a => ⟨mul_mem hc (h2 a).1, (h2 a).2⟩, ?_⟩
  simp only [smul_add, Finset.smul_sum, smul_smul]

lemma sum_mem_of_finset_lem_36 {ι : Type} (s : Finset ι) (x : ι → ExteriorAlgebra K Ω[K⁄L])
    (hx : ∀ a ∈ s, AuxStruct242 L O O' π n (x a)) : AuxStruct242 L O O' π n (∑ a ∈ s, x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_9410
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact aux_sym_9039 (hx a (Finset.mem_insert_self a s))
      (ih fun b hb => hx b (Finset.mem_insert_of_mem hb))

lemma aux_lem_8438 (h : auxDef_131 O π) (y : K) (m : ℕ) (u : Fin m → K)
    (hu : ∀ i, O.valuation (u i) = 1) :
    AuxStruct242 L O O' π m (ExteriorAlgebra.ι K (aux_decl_102 L y) * lam L m u) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [aux_eq_zero_lem_1812] using (aux_sym_9410 : AuxStruct242 L O O' π m 0)
  obtain ⟨j, w, hw, hdl⟩ := aux_eq_lem_14772 (L := L) h hy
  refine ⟨1, 1, ![(j : K)], ![u], ![1], ![Fin.cons w u], ?_, ?_, ?_⟩
  · intro a
    fin_cases a
    exact ⟨intCast_mem O' j, hu⟩
  · intro a
    fin_cases a
    refine ⟨one_mem O', fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw
    · simpa using hu i
  · rw [Fin.sum_univ_one, Fin.sum_univ_one, aux_eq_lem_11940]
    simp only [Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ, one_smul, hdl, map_add,
      map_smul, add_mul, smul_mul_assoc]

lemma aux_lem_28036 (h : auxDef_131 O π) (y : K) (m : ℕ) (u : Fin m → K)
    (hu : ∀ i, O.valuation (u i) = 1) :
    AuxStruct242 L O O' π (m + 1)
      (ExteriorAlgebra.ι K (aux_decl_102 L y) * (ExteriorAlgebra.ι K (aux_decl_102 L π) * lam L m u)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [aux_eq_zero_lem_1812] using (aux_sym_9410 : AuxStruct242 L O O' π (m + 1) 0)
  obtain ⟨j, w, hw, hdl⟩ := aux_eq_lem_14772 (L := L) h hy
  refine ⟨1, 0, ![-1], ![Fin.cons w u], Fin.elim0, Fin.elim0, ?_, fun a => a.elim0, ?_⟩
  · intro a
    fin_cases a
    refine ⟨neg_mem (one_mem O'), fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw
    · simpa using hu i
  · rw [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero, aux_eq_lem_11940]
    simp only [Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ, neg_smul, one_smul, hdl,
      map_add, map_smul, add_mul, smul_mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
      smul_zero, zero_add]
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := K) (aux_decl_102 L w) (aux_decl_102 L π)),
      neg_mul]

lemma aux_lem_28541 (h : auxDef_131 O π) (y : K) {x : ExteriorAlgebra K Ω[K⁄L]}
    (hx : AuxStruct242 L O O' π n x) : AuxStruct242 L O O' π (n + 1) (ExteriorAlgebra.ι K (aux_decl_102 L y) * x) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine aux_sym_9039 (sum_mem_of_finset_lem_36 _ _ fun a _ => ?_) (sum_mem_of_finset_lem_36 _ _ fun a _ => ?_)
  · rw [mul_smul_comm]
    exact aux_lem_14720 (h1 a).1 (aux_lem_28036 h y n (u a) (h1 a).2)
  · rw [mul_smul_comm]
    exact aux_lem_14720 (h2 a).1 (aux_lem_8438 h y (n + 1) (u' a) (h2 a).2)

lemma aux_lem_19192 (h : auxDef_131 O π) : ∀ (p : ℕ) (y : Fin (p + 1) → K), AuxStruct242 L O O' π p (lam L (p + 1) y)
  | 0, y => by
    rw [aux_eq_lem_11940]
    exact aux_lem_8438 h (y 0) 0 _ (fun i => i.elim0)
  | p + 1, y => by
    rw [aux_eq_lem_11940]
    exact aux_lem_28541 h (y 0) (aux_lem_19192 h p _)

end AuxNs5936

theorem AuxNs5936 : AuxStruct11 := by
  intro L K _ _ _ p O O' π ω h aux_sym_5417
  obtain ⟨t, c, y, hc, rfl⟩ := aux_sym_5417
  have h_step_45126 : AuxNs5936.AuxStruct242 L O O' π p
      ((aux_sym_198 L (fun a => c a / ∏ i, y a i) y : ⋀[K]^(p + 1) Ω[K⁄L]) :
        ExteriorAlgebra K Ω[K⁄L]) := by
    simp only [aux_sym_198, Submodule.coe_sum, AuxNs5936.prod_lem_36]
    exact AuxNs5936.sum_mem_of_finset_lem_36 _ _ fun a _ =>
      AuxNs5936.aux_lem_14720 (hc a) (AuxNs5936.aux_lem_19192 h p (y a))
  obtain ⟨t, t', g, u, g', u', h1, h2, he⟩ := h_step_45126
  refine ⟨t, t', g, u, g', u', h1, h2, ?_⟩
  apply Subtype.ext
  rw [he]
  simp only [aux_sym_198, Submodule.coe_add, Submodule.coe_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [show π * ∏ i, u a i = ∏ i, (Fin.cons π (u a) : Fin (p + 1) → K) i by
      rw [Fin.prod_cons], AuxNs5936.prod_lem_36, AuxNs5936.aux_eq_lem_11940]
    simp only [Fin.cons_zero, Fin.cons_succ]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [AuxNs5936.prod_lem_36]

end aux_sym_5167.AuxNs4944
