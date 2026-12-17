import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem14
import Proofs.Galois.GaloisIntermediateFieldNumberField62
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq15

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.aux_sym_3900
open MvPolynomial aux_sym_9078.aux_sym_3096 aux_sym_6671.N
variable {σ L : Type} [Field L] [CharZero L] {T : σ → L} {O V : ValuationSubring L}

theorem aux_lem_18959 : intermediateFieldRingHomAlgHomDef_4 := by
  intro σ L F _ _ _ _ _ T E φ ψ hT h
  have := hT.isAlgebraic_field
  have m : ∀ g : L ≃ₐ[E] L, ∀ a ∈ aux_decl_700 T, g a ∈ aux_decl_700 T := fun g a => mem_of_ring_hom_lem_37 (g : L →+* L) (eq_of_alg_hom_lem_170 (g.restrictScalars (AuxNs187 T)))
  obtain ⟨g, hg⟩ := eq_of_ring_hom_alg_hom_lem_33 (K := E) m φ ψ fun b ⟨c, e⟩ => h b (e ▸ c.2)
  exact ⟨g.restrictScalars _, fun a ha => g.commutes ⟨a, ha⟩, fun a ha =>
    (aux_lem_9595 φ (m g a ha)).trans ((hg ⟨a, ha⟩).symm.trans (aux_lem_9595 ψ ha).symm)⟩

theorem aux_decl_413 [Nonempty σ] (π : MvPolynomial σ ℤ) (hπ : Prime π) : ∃ x : ℕ → MvPolynomial σ ℤ, ∀ m n, π ∣ x m - x n → m = n := by
  classical
  by_cases h : ∃ c, π = C c
  · obtain ⟨c, rfl⟩ := h
    obtain ⟨i⟩ := ‹Nonempty σ›
    refine ⟨fun m => X i ^ m, fun m n d => by_contra fun ne => hπ.not_dvd_one ?_⟩
    have := (C_dvd_iff_dvd_coeff _ _).1 d (Finsupp.single i m)
    rw [coeff_sub, coeff_X_pow, coeff_X_pow, if_pos rfl, if_neg fun e => ne (Finsupp.single_injective i e).symm, sub_zero] at this
    exact C_1 (σ := σ) (R := ℤ) ▸ map_dvd C this
  · refine ⟨fun m => C m, fun m n d => by_contra fun ne => h ?_⟩
    rw [← map_sub, dvd_C_iff_exists (sub_ne_zero.2 (Nat.cast_injective.ne ne))] at d
    exact d.imp fun _ h => h.2

theorem aux_decl_266 [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) (i : σ) :
    ∃ δ : Derivation ℤ L L, ∀ x, δ (aux_sym_1037 T x) = aux_sym_1037 T (pderiv i x) := by
  obtain ⟨δ, h⟩ := AuxNs4558.aux_sym_1107 σ L T hT fun k => aux_sym_1037 T (pderiv i (X k))
  refine ⟨δ, fun x => ?_⟩
  induction x using MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, eq_intCast, map_intCast, δ.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, δ.leibniz, hp, pderiv_mul, map_add, map_mul, map_mul, show aux_sym_1037 T (X k) = T k from aeval_X _ _, h,
      smul_eq_mul, smul_eq_mul]
    ring

theorem top [Fintype σ] (𝔟 : Ideal (MvPolynomial σ ℤ)) (h : ∀ i, ∀ x ∈ 𝔟, pderiv i x ∈ 𝔟) (d : ℕ) : ∀ (ν : σ →₀ ℕ), ∀ P ∈ 𝔟,
    ν.degree = d → (∀ μ, P.coeff μ ≠ 0 → μ.degree ≤ d) → C ((∏ i, (ν i).factorial : ℕ) * P.coeff ν) ∈ 𝔟 := by
  classical
  induction d with
  | zero =>
    intro ν P m e H
    obtain rfl := (Finsupp.degree_eq_zero_iff ν).1 e
    convert m
    ext μ
    rw [coeff_C]
    split_ifs with c
    · simp [← c]
    · exact (by_contra fun n => c ((Finsupp.degree_eq_zero_iff μ).1 (Nat.le_zero.1 (H μ n))).symm : P.coeff μ = 0).symm
  | succ d ih =>
    intro ν P m e H
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (show ν ≠ 0 by rintro rfl; simp at e)
    obtain ⟨ν, rfl⟩ : ∃ μ, ν = μ + Finsupp.single i 1 :=
      ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
    have dg : ∀ μ : σ →₀ ℕ, (μ + Finsupp.single i 1).degree = μ.degree + 1 := fun μ => by simp
    have := ih ν _ (h i P m) (Nat.succ_injective ((dg ν).symm.trans e)) fun μ n => Nat.le_of_succ_le_succ
      ((dg μ).ge.trans (H _ (left_ne_zero_of_mul (coeff_pderiv P μ ▸ n))))
    convert this using 2
    rw [coeff_pderiv, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Finset.prod_congr rfl fun k hk => show ((ν + Finsupp.single i 1 : σ →₀ ℕ) k).factorial = (ν k).factorial by
        simp [Finset.ne_of_mem_erase hk], Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
    push_cast
    ring

theorem aux_lem_20167 : mvpolyPolyAlgHomDef_34 := by
  intro σ L _ _ _ _ _ T hT V g η Q ν hV hg u e dg
  have := hT.isAlgebraic_field
  obtain ⟨𝔟, h1, h2, h3⟩ := aux_sym_8626 (aux_lem_1971 hT.1) aux_decl_413 (aux_sym_8037 V hV) hg
  have := h1 _ (top 𝔟 (fun i x m => (aux_decl_266 hT i).elim fun δ h => h2 δ (fun x => ⟨_, h x⟩) x m _ (h x)) _ ν _
    (h3 η (aux_iff_lem_1591.2 u) Q e) dg fun μ n => le_totalDegree (mem_support_iff.2 n))
  rwa [eq_intCast, map_intCast] at this

omit [CharZero L] in
theorem aux_sym_4578.over {i : σ} (h : aux_sym_4578 (aux_sym_1037 T) V O) (l : O.valuation (T i) < 1) : Over (aux_sym_1037 T) (X i) O := by
  obtain ⟨π, hπ, o⟩ := h.1
  exact fun x => ⟨(o x).1, (o x).2.trans (hπ.associated_of_dvd X_prime ((o (X i)).2.1 (by simpa using l))).dvd_iff_dvd_left⟩
omit [CharZero L] in
theorem aux_sym_4578.aux_decl_318 (h : aux_sym_4578 (aux_sym_1037 T) V O) {a : L} (ha : a ∈ aux_decl_700 T) : a ∈ O := let ⟨_, _, o⟩ := h.1
  (aux_sym_10118 _).1 (aux_iff_lem_1957.1 ha) O fun x => (o x).1

theorem le_of_derivation_mvpoly_lem_7 [Fintype σ] [Nonempty σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {i : σ} {δ : Derivation ℤ L L}
    (hδ : ∀ x, δ (aux_sym_1037 T x) = aux_sym_1037 T (pderiv i x)) (h : Over (aux_sym_1037 T) (X i) O) {φ : L} (p0 : φ ≠ 0) {A : ℕ} (m : φ ∈ O)
    (u : ringHomAlgHomDef_20 (AuxNs187 T) (aux_sym_1037 T) O φ) (m' : T i ^ A / φ ∈ O) :
    ∃ a ≤ A, O.valuation φ = O.valuation (T i) ^ a ∧ O.valuation (T i * δ φ / φ - a) < 1 := by
  classical
  have := hT.isAlgebraic_field
  have d := of_mvpoly_lem_37 hT.1 h
  have t0 : T i ≠ 0 := hT.1.ne_zero i
  have l : O.valuation (T i) < 1 := d.lt
  have d1 : δ (T i) = 1 := by simpa using hδ (X i)
  have D : ∀ b ∈ O, ringHomAlgHomDef_20 (AuxNs187 T) (aux_sym_1037 T) O b → O.valuation (T i * δ b) ≤ O.valuation (T i) := fun b hb u => by
    rw [map_mul]
    exact mul_le_of_le_one_right' (aux_lem_474 (aux_sym_1508 (aux_lem_1971 hT.1) X_prime h (aux_decl_413 _ X_prime).choose_spec δ
      (fun x => hδ x ▸ (h _).1) hb u))
  have key : ∀ b, b ≠ 0 → ringHomAlgHomDef_20 (AuxNs187 T) (aux_sym_1037 T) O b → ∀ (e : ℕ) (k : ℤ), O.valuation b ^ e = O.valuation (T i) ^ k →
      O.valuation (e * (T i * δ b / b) - k) < 1 := fun b aux_sym_3389 u e k he => by
    have v := aux_sym_6978 t0 he
    have := (D _ (O.mem_of_valuation_le_one _ v.le) fun g hg => by
      rw [map_mul, map_pow, map_zpow₀, u g hg, eq_of_alg_hom_lem_170]).trans_lt l
    rwa [eq_div_of_mul_eq aux_sym_3389 (aux_eq_lem_8720 δ aux_sym_3389 t0 e k), d1, show T i * (b ^ e * T i ^ (-k) * (e * δ b - k * (1 / T i) * b) / b) =
      b ^ e * T i ^ (-k) * (e * (T i * δ b / b) - k) by field_simp, map_mul, v, one_mul] at this
  have n1 : φ / T i ^ (A + 1) ∉ O := fun n => l.ne (aux_sym_3945 (O.mem_of_valuation_le_one _ l.le) (by
    convert mul_mem m' n using 1
    rw [pow_succ]
    field_simp) t0)
  have ex : ∃ a, φ / T i ^ (a + 1) ∉ O := ⟨A, n1⟩
  have m1 : φ / T i ^ Nat.find ex ∈ O := by
    obtain e | ⟨a, e⟩ := (Nat.find ex).eq_zero_or_eq_succ_pred.imp_right fun e => (⟨_, e⟩ : ∃ a, Nat.find ex = a + 1)
    · rwa [e, pow_zero, div_one]
    · exact e ▸ not_not.1 (Nat.find_min ex (e ▸ a.lt_succ_self))
  have aux_sym_6544 := Nat.find_spec ex
  have aux_sym_3389 := div_ne_zero p0 (pow_ne_zero (Nat.find ex) t0)
  have ub : ringHomAlgHomDef_20 (AuxNs187 T) (aux_sym_1037 T) O (φ / T i ^ Nat.find ex) := fun g hg => by rw [map_div₀, map_pow, u g hg, eq_of_alg_hom_lem_170]
  have v0 := O.valuation.ne_zero_iff.2 t0
  have e : O.valuation φ = O.valuation (T i) ^ Nat.find ex := by
    rw [← div_eq_one_iff_eq (pow_ne_zero _ v0), ← map_pow, ← map_div₀]
    rw [pow_succ, ← div_div] at aux_sym_6544
    generalize φ / T i ^ Nat.find ex = b at m1 aux_sym_6544 aux_sym_3389 ub
    obtain ⟨e, k, e1, -, he⟩ := d.aux_sym_61 (Algebra.IsIntegral.isIntegral b) aux_sym_3389
    have l1 : O.valuation (e * (T i * δ b / b)) < 1 := by
      rw [← O.valuation_le_one_iff, not_le, map_div₀, one_lt_div₀ (zero_lt_iff.2 v0)] at aux_sym_6544
      rw [map_mul, map_div₀]
      exact aux_lt_lem_969 (le_of_valuation_lem_427 _ e) ((div_lt_one₀ (zero_le.trans_lt aux_sym_6544)).2 ((D b m1 ub).trans_lt aux_sym_6544))
    have := O.valuation.map_sub_lt l1 (key b aux_sym_3389 ub e k he)
    rw [sub_sub_cancel] at this
    rw [show k = 0 from by_contra fun n => this.ne (aux_lem_16886 d.nat n), zpow_zero] at he
    exact (pow_eq_one_iff_of_nonneg zero_le (Nat.one_le_iff_ne_zero.1 e1)).1 he
  exact ⟨_, Nat.find_min' ex n1, e, by simpa using key φ p0 u 1 (Nat.find ex) (by rw [pow_one, zpow_natCast, e])⟩

theorem aux_lem_21399 : auxDef_10665 := by
  intro σ L _ _ _ _ _ T hT i V φ A hV p0 hA u m
  have := hT.isAlgebraic_field
  obtain ⟨δ, hδ⟩ := aux_decl_266 hT i
  have c : ∀ O, aux_sym_4578 (aux_sym_1037 T) V O → O.valuation (T i) = 1 → O.valuation φ = 1 := fun O t e => aux_sym_3945 (u O t).1
    (aux_lem_21016 (w := T i ^ A) (by rw [map_pow, e, one_pow]) (div_eq_mul_inv _ φ ▸ m O t)) p0
  have F := fun O t l => le_of_derivation_mvpoly_lem_7 hT hδ (aux_sym_4578.over t l) p0 (u O t).1 (u O t).2 (m O t)
  obtain ⟨w, aux_sym_7635, aux_sym_3055, aux_sym_4725⟩ := aux_sym_9145 (aux_lem_1971 hT.1) (aux_sym_8037 V hV) (f := T i * δ φ / φ) fun O t => by
    obtain e | l := (aux_lem_474 (aux_sym_4578.aux_decl_318 t (aux_mem_lem_689 T i))).eq_or_lt
    · refine aux_lem_21016 (c O t e) ?_
      rw [mul_div_cancel₀ _ p0]
      exact mul_mem (aux_sym_4578.aux_decl_318 t (aux_mem_lem_689 T i)) (aux_iff_lem_1591.1 (aux_lem_6973 (aux_lem_1971 hT.1) aux_decl_413 (fun x => ⟨_, hδ x⟩) (aux_iff_lem_1591.2 u)) O t).1
    · obtain ⟨a, -, -, h⟩ := F O t l
      exact aux_sym_3679 h (natCast_mem O a)
  have G : ∀ O (a : ℕ), aux_sym_4578 (aux_sym_1037 T) V O → O.valuation (T i * δ φ / φ - a) < 1 → V.valuation (T i * δ φ / φ - a) < 1 :=
    fun O a t l => by
      have := t.2 (w * (T i * δ φ / φ - a)) (mul_sub w _ _ ▸ aux_sym_4725.sub _ (aux_sym_7635.mul _ (aux_iff_lem_1957.1 (natCast_mem _ a))))
        (map_mul O.valuation _ _ ▸ aux_lt_lem_969 (aux_lem_474 (aux_sym_4578.aux_decl_318 t (aux_iff_lem_1957.2 aux_sym_7635))) l)
      rwa [map_mul, aux_sym_3055, one_mul] at this
  have U : ∀ (x : L) (a b : ℕ), b ≤ A → V.valuation (x - a) < 1 → V.valuation (x - b) < 1 → b ≤ a := fun x a b hb h h' =>
    not_lt.1 fun l => by
      obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) ((Nat.sub_le _ _).trans hb)
      have := V.valuation.map_sub_lt h h'
      rw [sub_sub_sub_cancel_left, ← Nat.cast_sub l.le] at this
      rw [hq, mul_comm, Nat.cast_mul, map_mul] at hA
      exact (aux_lt_lem_969 (le_of_valuation_lem_427 _ q) this).ne hA
  by_cases ex : ∃ O, aux_sym_4578 (aux_sym_1037 T) V O ∧ O.valuation (T i) < 1
  · obtain ⟨O, t, l⟩ := ex
    obtain ⟨a, ha, -, h⟩ := F O t l
    refine ⟨a, ha, fun O' t' => ?_⟩
    obtain e | l := (aux_lem_474 (aux_sym_4578.aux_decl_318 t' (aux_mem_lem_689 T i))).eq_or_lt
    · rw [c O' t' e, e, one_pow]
    · obtain ⟨b, hb, e, h'⟩ := F O' t' l
      rwa [(U _ b a ha (G _ _ t' h') (G _ _ t h)).antisymm (U _ a b hb (G _ _ t h) (G _ _ t' h'))]
  · exact ⟨0, A.zero_le, fun O t => (c O t ((aux_lem_474 (aux_sym_4578.aux_decl_318 t (aux_mem_lem_689 T i))).eq_or_lt.resolve_right fun l => ex ⟨O, t, l⟩)).trans
      (pow_zero _).symm⟩

end aux_sym_6671.H.aux_sym_3900
