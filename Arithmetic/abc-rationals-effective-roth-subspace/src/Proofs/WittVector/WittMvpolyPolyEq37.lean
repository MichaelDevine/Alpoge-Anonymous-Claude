import Proofs.WittVector.WittPolyPrime
import Proofs.WittVector.WittPolySubmodule4
import Proofs.WittVector.WittMvpolySubmoduleEq53
import Proofs.WittVector.WittMvpolyPolyMem6
import Proofs.WittVector.WittPolyPrimeEqZero2

section

noncomputable section

namespace aux_sym_4781.aux_sym_5760

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial

section Roots

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem coeff_of_witt_lem_6 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply]

private abbrev wittRingHomDef_3 (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev wittRingHomDef_7 : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem coeff_eq_of_witt_lem (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (wittRingHomDef_3 i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem eq_of_witt_lem_6 {a b : WittVector p (Fin N → Ω)}
    (h : ∀ i, wittRingHomDef_3 i a = wittRingHomDef_3 i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeff_eq_of_witt_lem, coeff_eq_of_witt_lem, h]

private theorem eq_of_witt_lem_4 (i : Fin N) (a : WittVector p Ω) :
    wittRingHomDef_3 i (wittRingHomDef_7 a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_coeff_eq_lem_18 (i : Fin N) (f : Fin N → WittVector p Ω) :
    wittRingHomDef_3 i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem eval_eq_of_witt_lem (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    wittRingHomDef_3 i ((q.map wittRingHomDef_7).eval t) = q.eval (wittRingHomDef_3 i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (wittRingHomDef_3 (p := p) (Ω := Ω) i).comp wittRingHomDef_7 = RingHom.id _ :=
    RingHom.ext (eq_of_witt_lem_4 i)
  rw [this, Polynomial.map_id]

private theorem coeff_sum_of_witt_lem_4 {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω)) (i : Fin N) :
    (∑ j : Fin (M + 1), wittRingHomDef_7 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← WittVector.constantCoeff_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.map_coeff]
  rfl

end Roots

private theorem sum_eq_lem_876 {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0) (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) :
    ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

theorem aux_lem_30805 (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type)
      [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : AuxStruct4 K fun _ : ζ => n) (y : Ω),
      (∀ i, (evalProdDef ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ submoduleDef_45 p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, evalProdDef ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ submoduleDef_114 p K n x k' := by
  obtain ⟨c₂, hc₂⟩ := aux_lem_19167 N 2 n
  obtain ⟨c₄, hc₄⟩ := aux_lem_19167 1 (1 + M * c₂ + M * (N + 2)) n
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), Nat.succ_pos _, ?_⟩
  intro p _ K _ _ η ζ Ω _ _ x ε Z a R y hw hx aux_sym_5944 h_step_52766 hy
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have gen : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)) (l : ι),
      AuxNs4910 p K n F ((1 : ℕ) : ℝ) (F l) := fun F l => by
    rw [Nat.cast_one]; exact aux_lem_13677 K n F l
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have h_step_26496 : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : Fin N → Ω, v = fun i => (evalProdDef ε i).coeff 0 := ⟨_, rfl⟩
  have h_step_10806 : ∀ i, v i = d i * e i := fun i => by
    simp only [aux_sym_6589, hd, he, evalProdDef, ← hg, WittVector.mul_coeff_zero]
  have aux_sym_10642 : ∀ i, v i ≠ 0 := fun i => by rw [aux_sym_6589]; exact hw i
  have aux_sym_6653 : ∀ i, d i ≠ 0 := fun i => left_ne_zero_of_mul (h_step_10806 i ▸ aux_sym_10642 i)
  have he0 : ∀ i, e i ≠ 0 := fun i => right_ne_zero_of_mul (h_step_10806 i ▸ aux_sym_10642 i)
  obtain ⟨u₀, h_step_22970⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, h_step_22970]; exact mul_inv_cancel₀ (aux_sym_10642 i)
  have h_step_36023 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, AuxNs4910 p K n F ((1 : ℕ) : ℝ) (wittRingHomDef_7 (x l))) →
        ∀ m, AuxNs4910 p K n F ((1 : ℕ) : ℝ) ((g.map wittRingHomDef_7).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · rw [hm, show g.coeff N = 1 from h_step_26496 ▸ hgm.coeff_natDegree, map_one]
      simpa using (witt_lem_56 K n F 1).mono (Nat.cast_nonneg 1)
    · rw [coeff_eq_zero_of_natDegree_lt (h_step_26496 ▸ hm), map_zero]; exact aux_lem_26048 K n F _
  have h_step_3435 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, AuxNs4910 p K n F ((1 : ℕ) : ℝ) (wittRingHomDef_7 (x l))) →
        ∀ m, AuxNs4910 p K n F ((1 : ℕ) : ℝ) (((derivative g).map wittRingHomDef_7).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : AuxNs4910 p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using witt_lem_56 K n F (m + 1)
    simpa using (h_step_36023 F hF (m + 1)).mul h1
  have h_step_22460 : (g.map (wittRingHomDef_7 (N := N))).natDegree ≤ N := natDegree_map_le.trans h_step_26496.le
  have h_step_27621 : ((derivative g).map (wittRingHomDef_7 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [h_step_26496]; exact Nat.sub_le N 1))
  have h_step_49331 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      AuxNs4910 p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, AuxNs4910 p K n F ((1 : ℕ) : ℝ) (wittRingHomDef_7 (x l))) →
        AuxNs4910 p K n F ((N + 1) * 1 : ℕ)
          (((derivative g).map wittRingHomDef_7).eval (WittVector.teichmuller p e)) :=
    fun F aux_sym_7719 hF => AuxNs4910.eval _ (h_step_3435 F hF) aux_sym_7719 h_step_27621
  have h_step_28935 : (((derivative g).map wittRingHomDef_7).eval (WittVector.teichmuller p e)).coeff 0 = d :=
    funext fun i => by
      rw [coeff_eq_of_witt_lem, eval_eq_of_witt_lem]
      simp only [wittRingHomDef_3, WittVector.map_teichmuller, hd]
      exact aux_sym_4781.AuxNs265.coeff_eval_eq_of_witt_lem_6 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map wittRingHomDef_7).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, h_step_28935, WittVector.teichmuller_coeff_zero]
    funext i; exact (h_step_10806 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => wittRingHomDef_7 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have h_step_11509 : AuxNs4910 p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₁ none
  have h_step_35214 : AuxNs4910 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := gen F₂ none
  have h_step_50961 : AuxNs4910 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₂ (some none)
  have h_step_22963 : ∀ l, AuxNs4910 p K n F₁ ((1 : ℕ) : ℝ) (wittRingHomDef_7 (x l)) := fun l => gen F₁ (some l)
  have h_step_34779 : ∀ l, AuxNs4910 p K n F₂ ((1 : ℕ) : ℝ) (wittRingHomDef_7 (x l)) :=
    fun l => gen F₂ (some (some l))
  have hv₁ : AuxNs4910 p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := ((h_step_49331 F₁ h_step_11509 h_step_22963).mul h_step_11509).witt_coeff_lem
    rw [hΛ] at h
    exact h.mono (Nat.cast_le.2 (by omega))
  set AuxNs5709 := ((derivative g).map wittRingHomDef_7).eval (WittVector.teichmuller p e) *
    WittVector.teichmuller p u₀ with h_step_39728
  have hI : AuxNs4910 p K n F₂ ((N + 2 : ℕ) : ℝ) AuxNs5709 :=
    ((h_step_49331 F₂ h_step_50961 h_step_34779).mul h_step_35214).mono (Nat.cast_le.2 (by omega))
  have hI0 : AuxNs5709.coeff 0 = fun i => (e i)⁻¹ := by
    rw [h_step_39728, WittVector.mul_coeff_zero, h_step_28935, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, h_step_22970]
    rw [h_step_10806 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (aux_sym_6653 i), one_mul]
  set h_step_24351 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with h_step_16847
  have hε0 : h_step_24351.coeff 0 = e := by rw [h_step_16847, WittVector.coeff_mk, he]
  have h_step_56105 : (((derivative g).map wittRingHomDef_7).eval h_step_24351).coeff 0 = d := funext fun i => by
    rw [coeff_eq_of_witt_lem, eval_eq_of_witt_lem, h_step_16847, witt_coeff_eq_lem_18, hd]
  have h_step_9407 : AuxNs4910 p K n F₂ c₂ h_step_24351 := by
    refine hc₂ p K _ _ F₂ (g.map wittRingHomDef_7) h_step_24351 (e * u₀) h_step_22460
      (fun m => (h_step_36023 F₂ h_step_34779 m).mono (by norm_num)) ?_ ?_ ?_ ?_
    · refine eq_of_witt_lem_6 fun i => ?_
      rw [eval_eq_of_witt_lem, h_step_16847, witt_coeff_eq_lem_18, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, h_step_56105]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, h_step_22970]
      rw [h_step_10806 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (aux_sym_6653 i)]
    · rw [hε0]; exact h_step_50961.mono (by norm_num)
    · rw [map_mul]; exact (h_step_50961.mul h_step_35214).mono (by norm_num)
  set aux_sym_6885 : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j
    with h_step_4945
  have h_step_1054 : ∀ w, (∑ j : Fin (M + 1), wittRingHomDef_7 (x (a w j)) * AuxNs5709 ^ (j : ℕ)).coeff 0 =
      (aux_sym_6885 w).coeff 0 := fun w => by
    funext i
    rw [coeff_sum_of_witt_lem_4, hI0]
    simp only [h_step_4945, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (aux_sym_5944 i w)
    simp only [map_mul, map_pow, map_sum, WittVector.constantCoeff_apply] at hz
    exact sum_eq_lem_876 _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, AuxNs4910 p K n F₂ c₄ (aux_sym_6885 w) := fun w => by
    have hA : AuxNs4910 p K n F₂ (M * c₂ : ℕ) (h_step_24351 ^ M) := h_step_9407.pow M
    have hB : AuxNs4910 p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), wittRingHomDef_7 (x (a w j)) * h_step_24351 ^ (M - j))) :=
      AuxNs4910.aux_sym_191 <| sum_mem_of_witt_finset_lem_2 _ _ fun j _ => ((h_step_34779 _).mul (h_step_9407.pow (M - j))).mono
        (Nat.cast_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : AuxNs4910 p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), wittRingHomDef_7 (x (a w j)) * AuxNs5709 ^ (j : ℕ)) :=
      sum_mem_of_witt_finset_lem_2 _ _ fun j _ => ((h_step_34779 _).mul (hI.pow j)).mono (Nat.cast_le.2
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _))
    refine hc₄ p K _ _ F₂
      (C (h_step_24351 ^ M) * X + C (-(∑ j : Fin (M + 1), wittRingHomDef_7 (x (a w j)) * h_step_24351 ^ (M - j))))
      (aux_sym_6885 w) ((AuxNs5709 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine AuxNs4910.add ?_ ?_
      · split_ifs
        · exact hA.mono (Nat.cast_le.2 ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _)))
        · exact aux_lem_26048 K n F₂ _
      · split_ifs
        · exact hB.mono (Nat.cast_le.2 (Nat.le_add_right _ _))
        · exact aux_lem_26048 K n F₂ _
    · refine eq_of_witt_lem_6 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, h_step_16847, h_step_4945, witt_coeff_eq_lem_18,
        eq_of_witt_lem_4]
      rw [aux_sym_5944 i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [coeff_of_witt_lem_6, coeff_of_witt_lem_6, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← h_step_1054 w]
      exact hΨ.witt_coeff_lem.mono
        (Nat.cast_le.2 (Nat.add_le_add_right (Nat.le_add_right 1 _) _))
    · exact (hI.pow M).witt_coeff_lem.mono (Nat.cast_le.2 (Nat.le_add_left _ _))
  have h_step_31057 : ev K (fun _ : ζ => n) aux_sym_6885 R = fun _ => y := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ aux_sym_6885 R) = y
    rw [hy i]
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun _ => y : Fin N → Ω) ∈ submoduleDef_114 p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := le_of_witt_lem_8 hZc k (Submodule.mem_map_of_mem h_step_52766)
    rw [AlgHom.toLinearMap_apply, h_step_31057] at h
    exact aux_lem_8859 p K n F₂ (by push_cast; linarith) h
  have aux_sym_446 := aux_lem_5013 p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _
    hmem
  have h_step_6730 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, WittVector.constantCoeff_apply]
  have h1 : (∑ i, evalProdDef ε i ^ (c₄ * k + 1)).coeff 0 = ∑ i, v i ^ (c₄ * k + 1) := by
    rw [← WittVector.constantCoeff_apply, map_sum]
    simp only [map_pow, WittVector.constantCoeff_apply, aux_sym_6589]
  rw [h1, sum_pow_char_pow (p := p), Finset.sum_mul]
  convert sum_mem_of_witt_prime_lem_2 x e hn h_step_6730 aux_sym_446 using 2 with i
  simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]

end aux_sym_4781.aux_sym_5760
