module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem of_mvpoly_lem_202 {a b d : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) Φ d) :
    (mvpolyDef_159 p Φ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) d := by
  intro m hm
  apply hΦ
  intro h0
  apply hm
  rw [mvpolyDef_159, coeff_map, h0, map_zero]

theorem aux_lem_15582 (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (aux_sym_7392 a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (aux_sym_5167.AuxNs191.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (aux_sym_5167.AuxNs191.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [aux_sym_5167.AuxNs191.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (aux_sym_5167.AuxNs191.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (aux_sym_5167.AuxNs191.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [aux_sym_5167.AuxNs191.wt]
  rw [aux_sym_7392, ← mem_weightedHomogeneousSubmodule] at *
  exact Submodule.sub_mem _ h1 h2

theorem poly_lem_87 {a b E w : ℕ} {g : aux_sym_7579 p} {f : aux_sym_1448 p}
    (hg : g.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w) (hf : coeffDef_16 p a b E f) :
    coeffDef_16 p a b (E + w) (Polynomial.C g * f) := by
  intro j
  rw [Polynomial.coeff_C_mul]
  obtain ⟨h1, h2⟩ := hf j
  by_cases hj : E < p * (a + b) * j
  · rw [h2 hj, mul_zero]
    exact ⟨fun d hd => (hd (by simp)).elim, fun _ => rfl⟩
  · refine ⟨?_, fun h => by omega⟩
    have := hg.mul h1
    convert this using 1
    omega

theorem aux_eq_zero_lem_1780 {a b E : ℕ} (ha : 0 < a) {f : aux_sym_1448 p} (hf : coeffDef_16 p a b E f) (hE : E < a) :
    mvpolyPolySumDef_10 p b f = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hc : ∀ j, j ≠ 0 → f.coeff j = 0 := by
    intro j hj
    apply (hf j).2
    have h1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have h2 : a + b ≤ p * (a + b) := Nat.le_mul_of_pos_left _ hp
    have h3 : p * (a + b) ≤ p * (a + b) * j := Nat.le_mul_of_pos_right _ h1
    omega
  have hfC : f = Polynomial.C (f.coeff 0) := by
    ext j : 1
    rw [Polynomial.coeff_C]
    split_ifs with h
    · subst h; rfl
    · exact hc j h
  have hq := (hf 0).1
  have hd : pderiv 0 (f.coeff 0) = 0 := by
    rw [(f.coeff 0).as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [pderiv_monomial]
    have hw := hq (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [aux_sym_5167.AuxNs191.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul,
      mul_zero, Nat.sub_zero] at hw
    have h0 : m 0 = 0 := by
      rcases Nat.eq_zero_or_pos (m 0) with h | h
      · exact h
      · exfalso
        have : a ≤ m 0 * a := Nat.le_mul_of_pos_left a h
        omega
    simp [h0]
  have key : ∀ q : aux_sym_7579 p, pderiv 0 q = 0 → mvpolyPolySumDef_10 p b (Polynomial.C q) = 0 := by
    intro q aux_sym_2439
    rw [mvpolyPolySumDef_10, Polynomial.sum_C_index (by simp), aux_sym_2439, Polynomial.derivative_C, mul_zero, sub_zero,
      Polynomial.monomial_zero_right]
  rw [hfC]
  exact key _ hd

private theorem aux_lem_17689 (hN : polyPrimeDef_10) {a b E : ℕ} {f : aux_sym_1448 p} (hf : coeffDef_16 p a b E f) (k : ℕ) :
    coeffDef_16 p a b (E - k * a) ((mvpolyPolySumDef_10 p b)^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have e : E - (k + 1) * a = E - k * a - a := by rw [add_mul, one_mul, Nat.sub_sub]
    rw [e]
    exact (hN p a b (E - k * a) _ 0).1 ih

theorem poly_le_lem_26 (hN : polyPrimeDef_10) (b : ℕ) (f : aux_sym_1448 p) (k : ℕ) :
    ((mvpolyPolySumDef_10 p b)^[k] f).natDegree ≤ f.natDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ((hN p 0 b 0 _ 0).2.1) ih

theorem aux_lem_25346 (hI : primeDef_186) {a b r : ℕ} {h : aux_sym_7579 p} {om Q : aux_sym_1448 p} (hom : polyDef_69 p a b h om)
    (hQ : polyFinsetSumDef_2 p a b h om r Q) (k : ℕ) : polyFinsetSumDef_2 p a b h om (r - k) ((mvpolyPolySumDef_10 p b)^[k] Q) := by
  induction k with
  | zero => simpa using hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← Nat.sub_sub]
    exact hI p a b (r - k) h om _ hom ih

theorem eval_eq_of_mvpoly_lem_49 (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ) :
    eval (fun j => (x j : aux_sym_7328 p)) (mvpolyDef_159 p Φ) = ((eval x Φ : ℤ) : aux_sym_7328 p) := by
  rw [mvpolyDef_159, eval_map]
  have := eval₂_comp_left (Int.castRingHom (aux_sym_7328 p)) (RingHom.id ℤ) x Φ
  simpa [Function.comp_def] using this.symm

end

theorem aux_lem_2515 (h_step_51161 : mvpolyDef_132) (h_step_32674 : aux_decl_199) (h_step_29700 : mvpolyPolyZmodDef_4) (h_step_15327 : polyPrimeFinsetDef_6)
    (h_step_8958 : primeDef_151) (h_step_50710 : primeDef_186) (h_step_10332 : polyPrimeDef_6) (h_step_37496 : primeCoprimeDef_8) (h_step_24345 : polyPrimeDef_10)
    (h_step_46853 : mvpolyZmodPrimeDef_5) (h_step_48742 : primeCoprimeDef_3) (h_step_51259 : mvpolyPrimeEvalDef_2) (h_step_14339 : polyPrimeEvalDef_6) (h_step_38021 : mvpolyPrimeCoeffDef_11) : mvpolyPolyZmodDef_2 := by
  intro p _ a b δ ν l m Φ x hΦ h_step_52168 hν aux_sym_8215 hrel hdir hx
  have ha : 0 < a := hΦ.pos
  have hb : 0 < b := lt_of_lt_of_le hΦ.pos hΦ.le
  have hdvd : a * b ∣ δ := h_step_51161 a b δ Φ hΦ
  have h_step_39298 : δ < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have aux_sym_6233 : b < p := by have := hΦ.aux_sym_7269; omega
  have h_step_45953 : a * b < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := hΦ.aux_sym_7269; omega) hdvd) h_step_39298
  have h_step_40697 : ¬ (p : ℤ) ∣ x 0 * x 1 := fun h => hx (h.mul_right _)
  have h_step_6692 : mvpolyDef_159 p Φ ≠ 0 := h_step_52168.1.ne_zero
  obtain ⟨T, E, h_step_37660, h_step_40890, h_step_37008⟩ := h_step_32674 a b δ ν p ha hΦ.le hΦ.aux_sym_1175 hΦ.aux_sym_7269 hdvd hν aux_sym_8215
  obtain ⟨Q₁, hQ₁, h_step_44608, h_step_24199, h_step_33606⟩ :=
    h_step_29700 p a b δ E T ν l m Φ ha hb hΦ.aux_sym_1175 hdvd h_step_39298 hΦ.iso h_step_6692 hrel hdir h_step_40890
  have h_step_5379 := h_step_46853 p a b δ Φ l m hΦ.iso hrel hdir
  have h_step_53228 := h_step_48742 p a b x ha hb hΦ.aux_sym_1175 h_step_45953 h_step_40697
  have h_step_49415 := h_step_51259 p a b δ Φ x hΦ h_step_52168 h_step_39298 hx
  obtain ⟨i, aux_sym_6003, h_step_14342, h_step_31904⟩ : ∃ i, i ≤ p - 1 ∧
      polyFinsetSumDef_2 p a b (mvpolyDef_159 p (aux_sym_7392 a b x)) (mvpolyPolyDef_21 p b (aux_sym_7392 a b x)) i Q₁ ∧
      ∀ k, i < k → k ≤ p - 1 → ¬ polyFinsetSumDef_2 p a b (mvpolyDef_159 p (aux_sym_7392 a b x)) (mvpolyPolyDef_21 p b (aux_sym_7392 a b x)) k Q₁ := by
    classical
    let P : ℕ → Prop := fun k => polyFinsetSumDef_2 p a b (mvpolyDef_159 p (aux_sym_7392 a b x)) (mvpolyPolyDef_21 p b (aux_sym_7392 a b x)) k Q₁
    exact ⟨Nat.findGreatest P (p - 1), Nat.findGreatest_le _,
      Nat.findGreatest_spec (P := P) (Nat.zero_le _) (h_step_8958 p a b _ _ Q₁ h_step_53228),
      fun k hk aux_sym_11025 => Nat.findGreatest_is_greatest (P := P) hk aux_sym_11025⟩
  have h_step_24761 : T ≤ (δ + ν + 2) ^ 3 := by
    have : T ≤ 2 * δ * T := Nat.le_mul_of_pos_left T (by have := hΦ.aux_sym_7269; omega)
    omega
  have h_step_18917 : Q₁.natDegree < p := by
    have : (δ + ν + 2) ^ 3 ≤ (δ + ν + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_step_12033 := h_step_15327 p a b E Q₁.natDegree 2 ![mvpolyDef_159 p Φ, mvpolyDef_159 p (aux_sym_7392 a b x)]
    ![mvpolyPolyAlgHomDef_35 p a b l m Φ, mvpolyPolyDef_21 p b (aux_sym_7392 a b x)] ![δ, a * b] ![p * ν, i] Q₁ ha hb aux_sym_6233 hQ₁ rfl h_step_18917 h_step_44608
    (Fin.forall_fin_two.mpr ⟨⟨of_mvpoly_lem_202 hΦ.iso, h_step_5379, h_step_33606⟩,
      ⟨of_mvpoly_lem_202 (aux_lem_15582 a b x), h_step_53228, h_step_14342⟩⟩)
    (by
      intro s t hst
      fin_cases s <;> fin_cases t
      · exact absurd rfl hst
      · exact h_step_49415.symm
      · exact h_step_49415
      · exact absurd rfl hst)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h_step_12033
  obtain ⟨hi1, h_step_8288⟩ := h_step_37008 Q₁.natDegree i h_step_24199 h_step_12033
  have hnot : ¬ polyFinsetSumDef_2 p a b (mvpolyDef_159 p (aux_sym_7392 a b x)) (mvpolyPolyDef_21 p b (aux_sym_7392 a b x)) (i + 1) Q₁ :=
    h_step_31904 (i + 1) (Nat.lt_succ_self i) (by omega)
  have hz := h_step_37496 p a b E i x Q₁ ha hb hΦ.aux_sym_1175 h_step_45953 h_step_40697 h_step_44608 hi1 h_step_14342 hnot
  have aux_sym_6647 : ∀ f : aux_sym_1448 p, f = 0 → aux_decl_613 p a b x f = 0 := by
    intro f hf
    have := h_step_14339 p a b x 0
    rw [map_zero, map_zero] at this
    rw [hf, this]
  have h_step_7489 : i * a ≤ E := by
    by_contra hlt
    push_neg at hlt
    have hk : E / a < i := (Nat.div_lt_iff_lt_mul ha).mpr hlt
    have aux_sym_3024 : E - E / a * a < a := by
      have h1 := Nat.div_add_mod E a
      have h2 := Nat.mod_lt E ha
      rw [mul_comm] at h1
      omega
    have h0 : (mvpolyPolySumDef_10 p b)^[E / a + 1] Q₁ = 0 := by
      rw [Function.iterate_succ_apply']
      exact aux_eq_zero_lem_1780 ha (aux_lem_17689 h_step_24345 h_step_44608 (E / a)) aux_sym_3024
    have h_step_14565 : mvpolyPolySumDef_10 p b 0 = 0 := by
      have h := (h_step_24345 p a b 0 0 0).2.2.2
      simpa using h
    have : (mvpolyPolySumDef_10 p b)^[i] Q₁ = 0 := by
      have e : i = (i - (E / a + 1)) + (E / a + 1) := by omega
      rw [e, Function.iterate_add_apply, h0]
      exact Function.iterate_fixed h_step_14565 _
    exact hz (aux_sym_6647 _ this)
  refine ⟨Polynomial.C (mvpolyDef_159 p Φ ^ i) * (mvpolyPolySumDef_10 p b)^[i] Q₁, E - i * a + i * δ, T, ?_, h_step_37660, ?_, ?_, ?_, ?_⟩
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans (poly_le_lem_26 h_step_24345 b Q₁ i) h_step_24199)
  · have hw := (of_mvpoly_lem_202 (p := p) hΦ.iso).pow i
    rw [smul_eq_mul] at hw
    exact poly_lem_87 hw (aux_lem_17689 h_step_24345 h_step_44608 i)
  · have e1 : i * (δ - a) + i * a = i * δ := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by have := hΦ.aux_sym_7269; omega)]
    have e : E - i * a + i * δ = E + i * (δ - a) := by omega
    rw [e]
    exact h_step_8288
  · have hip : i ≤ p * ν := le_trans (by omega) (Nat.le_mul_of_pos_right p hν)
    have h1 := aux_lem_25346 h_step_50710 h_step_5379 h_step_33606 i
    have h2 := h_step_10332 p a b (p * ν - i) i (mvpolyDef_159 p Φ) 1 _ _ h1
    rwa [mul_one, Nat.sub_add_cancel hip] at h2
  · have hC : aux_decl_613 p a b x (Polynomial.C (mvpolyDef_159 p Φ ^ i)) ≠ 0 := by
      rw [h_step_14339, map_pow, eval_eq_of_mvpoly_lem_49]
      refine pow_ne_zero _ ?_
      rw [Ne, CharP.intCast_eq_zero_iff (aux_sym_7328 p) p]
      exact fun h => hx (Dvd.dvd.mul_left h _)
    have hmul : aux_decl_613 p a b x (Polynomial.C (mvpolyDef_159 p Φ ^ i) * (mvpolyPolySumDef_10 p b)^[i] Q₁) =
        aux_decl_613 p a b x (Polynomial.C (mvpolyDef_159 p Φ ^ i)) * aux_decl_613 p a b x ((mvpolyPolySumDef_10 p b)^[i] Q₁) := by
      simp only [aux_decl_613, map_mul]
    rw [hmul]
    exact mul_ne_zero hC hz

end aux_sym_5167.AuxNs191.aux_sym_9507
