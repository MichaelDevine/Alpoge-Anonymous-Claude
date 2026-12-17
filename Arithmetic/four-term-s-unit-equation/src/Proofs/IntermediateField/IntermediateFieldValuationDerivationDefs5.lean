import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation34

noncomputable section

namespace aux_sym_5167.AuxNs899

open Classical aux_sym_5167.AuxNs3564 Polynomial IntermediateField Module

namespace AuxNs3884

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]

structure aux_sym_1204 (K : Type) [NormedField K] [Algebra K F] (w : Valuation F Γ) (π : Γ) (e : F → F) :
    Prop where
  add : ∀ g h, w (e (g + h) - e g - e h) ≤ π * max (w g) (w h)
  mul : ∀ g h, w (e (g * h) - g * e h - h * e g) ≤ π * (w g * w h)
  aux_sym_2745 : ∀ t : K, e (algebraMap K F t) = 0

variable {w : Valuation F Γ} {π : Γ} {e : F → F}

theorem aux_sym_1204.aux_sym_256 (h : aux_sym_1204 K w π e) : e 0 = 0 := by
  have h0 := h.add 0 0
  rw [add_zero, sub_self, zero_sub, Valuation.map_neg, Valuation.map_zero, max_self,
    mul_zero] at h0
  exact (Valuation.zero_iff w).1 (le_antisymm h0 zero_le)

theorem aux_sym_1204.aux_sym_39 (h : aux_sym_1204 K w π e) {ι : Type} (s : Finset ι) (f : ι → F) (r : Γ)
    (h1 : ∀ i ∈ s, w (f i) ≤ r) (h2 : ∀ i ∈ s, w (e (f i)) ≤ π * r) :
    w (e (∑ i ∈ s, f i)) ≤ π * r := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, h.aux_sym_256, Valuation.map_zero]; exact zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs : w (∑ i ∈ s, f i) ≤ r :=
      w.map_sum_le (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have e1 := h.add (f a) (∑ i ∈ s, f i)
    have aux_sym_8526 : e (f a + ∑ i ∈ s, f i) = (e (f a + ∑ i ∈ s, f i) - e (f a) - e (∑ i ∈ s, f i))
        + e (f a) + e (∑ i ∈ s, f i) := by ring
    rw [aux_sym_8526]
    refine w.map_add_le (w.map_add_le (e1.trans ?_) (h2 a (Finset.mem_insert_self a s)))
      (ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h2 i (Finset.mem_insert_of_mem hi)))
    exact mul_le_mul_right (max_le (h1 a (Finset.mem_insert_self a s)) hs) π

theorem aux_sym_1204.pow (h : aux_sym_1204 K w π e) {z : F} (hz : w z ≤ 1) (h_step_7548 : e z = 0) (n : ℕ) :
    w (e (z ^ n)) ≤ π := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap K F), h.aux_sym_2745, Valuation.map_zero]; exact zero_le
  | succ n ih =>
    have e1 := h.mul (z ^ n) z
    rw [h_step_7548, mul_zero, sub_zero] at e1
    have aux_sym_8526 : e (z ^ (n + 1)) = (e (z ^ n * z) - z * e (z ^ n)) + z * e (z ^ n) := by
      rw [pow_succ]; ring
    rw [aux_sym_8526]
    refine w.map_add_le (e1.trans ?_) ?_
    · calc π * (w (z ^ n) * w z) ≤ π * 1 :=
            mul_le_mul_right (mul_le_one' (by rw [map_pow]; exact pow_le_one' hz n) hz) π
        _ = π := mul_one π
    · rw [map_mul]
      calc w z * w (e (z ^ n)) ≤ 1 * π := mul_le_mul' hz ih
        _ = π := one_mul π

theorem aux_sym_1204.aux_decl_80 (h : aux_sym_1204 K w π e) {z : F} (hz : w z ≤ 1) (h_step_7548 : e z = 0) (P : K[X]) :
    w (e (aeval z P)) ≤ π * P.support.sup fun n => w (algebraMap K F (P.coeff n)) := by
  set r := P.support.sup fun n => w (algebraMap K F (P.coeff n)) with hr
  have hle : ∀ i ∈ P.support, w (algebraMap K F (P.coeff i)) ≤ r := fun i hi =>
    Finset.le_sup (f := fun n => w (algebraMap K F (P.coeff n))) hi
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
  refine h.aux_sym_39 _ _ r (fun i hi => ?_) (fun i hi => ?_)
  · rw [map_mul, map_pow]
    calc w (algebraMap K F (P.coeff i)) * w z ^ i ≤ r * 1 :=
          mul_le_mul' (hle i hi) (pow_le_one' hz i)
      _ = r := mul_one r
  · have e1 := h.mul (algebraMap K F (P.coeff i)) (z ^ i)
    rw [h.aux_sym_2745, mul_zero, sub_zero] at e1
    have aux_sym_8526 : e (algebraMap K F (P.coeff i) * z ^ i) =
        (e (algebraMap K F (P.coeff i) * z ^ i) - algebraMap K F (P.coeff i) * e (z ^ i)) +
          algebraMap K F (P.coeff i) * e (z ^ i) := by ring
    rw [aux_sym_8526]
    refine w.map_add_le (e1.trans ?_) ?_
    · refine mul_le_mul_right ?_ π
      calc w (algebraMap K F (P.coeff i)) * w (z ^ i) ≤ r * 1 :=
            mul_le_mul' (hle i hi) (by rw [map_pow]; exact pow_le_one' hz i)
        _ = r := mul_one r
    · rw [map_mul, mul_comm]
      exact mul_le_mul' (h.pow hz h_step_7548 i) (hle i hi)

theorem aux_sym_1204.aux_decl_448 (h : aux_sym_1204 K w π e) {g k : F} (hk : k ≠ 0) (hg : w (e g) ≤ π * w g)
    (hk' : w (e k) ≤ π * w k) : w (e (g / k)) ≤ π * w (g / k) := by
  have hgq : g = k * (g / k) := (mul_div_cancel₀ g hk).symm
  have e1 := h.mul k (g / k)
  rw [← hgq] at e1
  have hwk : w k ≠ 0 := (Valuation.ne_zero_iff w).2 hk
  have key : w (k * e (g / k)) ≤ w k * (π * w (g / k)) := by
    have aux_sym_8526 : k * e (g / k) = e g - g / k * e k - (e g - k * e (g / k) - g / k * e k) := by ring
    rw [aux_sym_8526]
    refine w.map_sub_le (w.map_sub_le ?_ ?_) ?_
    · calc w (e g) ≤ π * w g := hg
        _ = w k * (π * w (g / k)) := by rw [hgq, map_mul, mul_left_comm, ← hgq]
    · rw [map_mul]
      calc w (g / k) * w (e k) ≤ w (g / k) * (π * w k) := mul_le_mul_right hk' _
        _ = w k * (π * w (g / k)) := by ac_rfl
    · calc _ ≤ π * (w k * w (g / k)) := e1
        _ = w k * (π * w (g / k)) := mul_left_comm _ _ _
  rw [map_mul] at key
  calc w (e (g / k)) = (w k)⁻¹ * (w k * w (e (g / k))) := (inv_mul_cancel_left₀ hwk _).symm
    _ ≤ (w k)⁻¹ * (w k * (π * w (g / k))) := mul_le_mul_right key _
    _ = π * w (g / k) := inv_mul_cancel_left₀ hwk _

end AuxNs3884

namespace AuxNs3884

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
variable {w : Valuation F Γ} {π : Γ} {e : F → F}

theorem aux_sym_1204.aux_decl_49 (h : aux_sym_1204 K w π e) (x : Fin 3 → F)
    (hI : ∀ A : MvPolynomial (Fin 3) K, (∀ m, ‖A.coeff m‖ ≤ 1) → w (MvPolynomial.aeval x A) ≤ 1)
    (hx : ∀ n, e (x n) = MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) K)) * e (x 2))
    (hx1 : ∀ n, w (MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) K))) ≤ 1)
    (hxw : ∀ n, w (x n) ≤ 1) (A : MvPolynomial (Fin 3) K) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    w (e (MvPolynomial.aeval x A) - MvPolynomial.aeval x (MvPolynomial.pderiv 2 A) * e (x 2)) ≤ π ∧
      w (MvPolynomial.aeval x (MvPolynomial.pderiv 2 A)) ≤ 1 := by
  induction A using MvPolynomial.induction_on'' with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, zero_mul, sub_zero, h.aux_sym_2745]
    exact ⟨zero_le, zero_le⟩
  | monomial_add a b f ha hb hf hm =>
    have aux_sym_8343 : f.coeff a = 0 := by simpa using ha
    have h_step_275 : ∀ m, ‖f.coeff m‖ ≤ 1 := by
      intro m
      by_cases aux_sym_10627 : m = a
      · subst aux_sym_10627; simp [aux_sym_8343]
      · have := hA m
        rwa [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_neg (Ne.symm aux_sym_10627),
          zero_add] at this
    have h_step_5902 : ∀ m, ‖(MvPolynomial.monomial a b).coeff m‖ ≤ 1 := by
      intro m
      rw [MvPolynomial.coeff_monomial]
      split_ifs with aux_sym_10627
      · subst aux_sym_10627
        have := hA a
        rwa [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, aux_sym_8343,
          add_zero] at this
      · simp
    obtain ⟨hm1, aux_sym_3668⟩ := hm h_step_5902
    obtain ⟨hf1, hf2⟩ := hf h_step_275
    set M := MvPolynomial.aeval x (MvPolynomial.monomial a b)
    set f' := MvPolynomial.aeval x f
    set aux_sym_1133 := MvPolynomial.aeval x (MvPolynomial.pderiv 2 (MvPolynomial.monomial a b))
    set aux_sym_3724 := MvPolynomial.aeval x (MvPolynomial.pderiv 2 f)
    have hsum : MvPolynomial.aeval x (MvPolynomial.monomial a b + f) = M + f' := map_add _ _ _
    have h_step_2851 : MvPolynomial.aeval x (MvPolynomial.pderiv 2 (MvPolynomial.monomial a b + f)) =
        aux_sym_1133 + aux_sym_3724 := by rw [map_add, map_add]
    rw [hsum, h_step_2851]
    refine ⟨?_, w.map_add_le aux_sym_3668 hf2⟩
    have e1 := h.add M f'
    have aux_sym_8526 : e (M + f') - (aux_sym_1133 + aux_sym_3724) * e (x 2) =
        (e (M + f') - e M - e f') + (e M - aux_sym_1133 * e (x 2)) + (e f' - aux_sym_3724 * e (x 2)) := by ring
    rw [aux_sym_8526]
    refine w.map_add_le (w.map_add_le (e1.trans ?_) hm1) hf1
    calc π * max (w M) (w f') ≤ π * 1 := mul_le_mul_right (max_le (hI _ h_step_5902) (hI _ h_step_275)) π
      _ = π := mul_one π
  | mul_X q n hq =>
    have h_step_37499 : ∀ m, ‖q.coeff m‖ ≤ 1 := by
      intro m
      have := hA (m + Finsupp.single n 1)
      rwa [MvPolynomial.coeff_mul_X] at this
    obtain ⟨aux_sym_1386, aux_sym_5010⟩ := hq h_step_37499
    have hqw := hI q h_step_37499
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      MvPolynomial.aeval_X]
    set Q := MvPolynomial.aeval x q
    set aux_sym_10281 := MvPolynomial.aeval x (MvPolynomial.pderiv 2 q)
    set dX := MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) K))
    refine ⟨?_, w.map_add_le ?_ ?_⟩
    · have e1 := h.mul Q (x n)
      rw [hx n] at e1
      have aux_sym_8526 : e (Q * x n) - (Q * dX + x n * aux_sym_10281) * e (x 2) =
          (e (Q * x n) - Q * (dX * e (x 2)) - x n * e Q) + x n * (e Q - aux_sym_10281 * e (x 2)) := by ring
      rw [aux_sym_8526]
      refine w.map_add_le (e1.trans ?_) ?_
      · calc π * (w Q * w (x n)) ≤ π * 1 := mul_le_mul_right (mul_le_one' hqw (hxw n)) π
          _ = π := mul_one π
      · rw [map_mul]
        calc w (x n) * w (e Q - aux_sym_10281 * e (x 2)) ≤ 1 * π := mul_le_mul' (hxw n) aux_sym_1386
          _ = π := one_mul π
    · rw [map_mul]; exact mul_le_one' hqw (hx1 n)
    · rw [map_mul]; exact mul_le_one' (hxw n) aux_sym_5010

theorem aux_sym_93 {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a b : L)
    (A : MvPolynomial (Fin 3) R) :
    derivative (MvPolynomial.aeval ![C a, C b, (X : L[X])] A) =
      MvPolynomial.aeval ![C a, C b, (X : L[X])] (MvPolynomial.pderiv 2 A) := by
  induction A using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply]
  | add A B hA hB => simp [hA, hB]
  | mul_X A n hA =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, map_add,
      derivative_mul, hA]
    fin_cases n <;> simp [MvPolynomial.pderiv_X] <;> ring

theorem aux_sym_4309 {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
    [Algebra L F] [IsScalarTower K L F] (a b : L) (t : F) (A : MvPolynomial (Fin 3) K) :
    aeval t (MvPolynomial.aeval ![C a, C b, (X : L[X])] A) =
      MvPolynomial.aeval ![algebraMap L F a, algebraMap L F b, t] A := by
  induction A using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  | add A B hA hB => simp [hA, hB]
  | mul_X A n hA =>
    simp only [map_mul, MvPolynomial.aeval_X, hA]
    fin_cases n <;> simp

theorem aeval_lem {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
    [Algebra L F] [IsScalarTower K L F] (a b : L) (A : MvPolynomial (Fin 3) K) :
    (MvPolynomial.aeval ![C a, C b, (X : L[X])] A).map (algebraMap L F) =
      MvPolynomial.aeval ![C (algebraMap L F a), C (algebraMap L F b), (X : F[X])] A := by
  induction A using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  | add A B hA hB => simp [hA, hB]
  | mul_X A n hA =>
    simp only [map_mul, MvPolynomial.aeval_X, hA, Polynomial.map_mul]
    fin_cases n <;> simp

end AuxNs3884

namespace AuxNs3884

theorem mvpoly_aeval_ne_zero_of_valuation_lem {K F : Type} [NormedField K] [CharZero K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z η : F) (Φ : MvPolynomial (Fin 3) K)
    (h_step_38659 : ∀ P : K[X], w (aeval z P) = P.support.sup fun n => w (algebraMap K F (P.coeff n)))
    (gen : K⟮z, η⟯ = ⊤) (one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    (root : η = MvPolynomial.aeval ![z, 0, η] Φ)
    (least : (X - MvPolynomial.aeval ![C z, C 0, X] Φ : F[X]).natDegree = finrank K⟮z⟯ F) :
    1 - MvPolynomial.aeval ![z, 0, η] (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
  have : CharZero K⟮z⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮z⟯).injective
  set aux_sym_10856 : K⟮z⟯ := AdjoinSimple.gen K z
  set g : (K⟮z⟯)[X] := X - MvPolynomial.aeval ![C aux_sym_10856, C 0, X] Φ with hg
  have h_step_45742 : algebraMap K⟮z⟯ F aux_sym_10856 = z := rfl
  have aux_sym_5060 : g.map (algebraMap K⟮z⟯ F) = X - MvPolynomial.aeval ![C z, C 0, X] Φ := by
    rw [hg, Polynomial.map_sub, Polynomial.map_X, aeval_lem, h_step_45742, map_zero]
  have aux_sym_8921 : g.natDegree = finrank K⟮z⟯ F := by
    rw [← least, ← aux_sym_5060, Polynomial.natDegree_map]
  have aux_sym_398 : ∀ t : F, aeval t g = t - MvPolynomial.aeval ![z, 0, t] Φ := by
    intro t; rw [hg, map_sub, aeval_X, aux_sym_4309, h_step_45742, map_zero]
  have h_step_39178 : ∀ t : F, aeval t (derivative g) =
      1 - MvPolynomial.aeval ![z, 0, t] (MvPolynomial.pderiv 2 Φ) := by
    intro t; rw [hg, derivative_sub, derivative_X, aux_sym_93, map_sub, map_one, aux_sym_4309, h_step_45742,
      map_zero]
  have h_step_27380 : aeval η g = 0 := by rw [aux_sym_398, ← root, sub_self]
  rw [← h_step_39178]
  by_cases hg0 : g = 0
  · exfalso
    have h0 := h_step_39178 0
    rw [hg0, derivative_zero, map_zero] at h0
    set B := MvPolynomial.pderiv 2 Φ
    set P : K[X] := MvPolynomial.aeval ![(X : K[X]), 0, 0] B with hP
    have hPz : MvPolynomial.aeval ![z, 0, 0] B = aeval z P := by
      rw [hP, MvPolynomial.comp_aeval_apply]
      have : (fun i => aeval z (![(X : K[X]), 0, 0] i)) = ![z, 0, 0] := by
        funext i; fin_cases i <;> simp
      rw [this]
    have hP0 : P.coeff 0 = Φ.coeff (Finsupp.single 2 1) := by
      rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_aeval_eq_eval, hP,
        MvPolynomial.comp_aeval_apply]
      have : (fun i => (aeval (0 : K)) (![(X : K[X]), 0, 0] i)) = 0 := by
        funext i; fin_cases i <;> simp
      rw [this, MvPolynomial.aeval_zero, Algebra.algebraMap_self, RingHom.id_apply,
        MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]
      simp
    have hc : (1 - P).coeff 0 ≠ 0 := by
      rw [coeff_sub, coeff_one_zero, hP0, sub_ne_zero]
      intro h1; rw [← h1, norm_one] at one; exact lt_irrefl _ one
    have hw : w (aeval z (1 - P)) ≠ 0 := by
      rw [h_step_38659]
      intro h2
      have h3 := Finset.le_sup (f := fun n => w (algebraMap K F ((1 - P).coeff n)))
        (mem_support_iff.2 hc)
      rw [h2] at h3
      exact ((Valuation.ne_zero_iff w).2 ((_root_.map_ne_zero _).2 hc)) (le_antisymm h3 zero_le)
    apply hw
    rw [map_sub, map_one, ← hPz, ← h0, Valuation.map_zero]
  · have hint : IsIntegral K⟮z⟯ η := IsAlgebraic.isIntegral ⟨g, hg0, h_step_27380⟩
    obtain ⟨q, hq⟩ := minpoly.dvd K⟮z⟯ η h_step_27380
    have htop : K⟮z⟯⟮η⟯ = ⊤ := by
      have h := adjoin_simple_adjoin_simple K (α := z) η
      rw [gen] at h
      rw [eq_top_iff]; intro y _
      have : y ∈ (K⟮z⟯⟮η⟯).restrictScalars K := by rw [h]; trivial
      exact this
    have h_step_2636 : (minpoly K⟮z⟯ η).natDegree = finrank K⟮z⟯ F := by
      rw [← adjoin.finrank hint, htop, finrank_top']
    have hμ0 : minpoly K⟮z⟯ η ≠ 0 := minpoly.ne_zero hint
    have aux_sym_2439 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hg0 hq
    have h_step_32603 : q.natDegree = 0 := by
      have := congrArg natDegree hq
      rw [natDegree_mul hμ0 aux_sym_2439, aux_sym_8921, ← h_step_2636] at this
      omega
    rw [hq, derivative_mul, eq_C_of_natDegree_eq_zero h_step_32603, derivative_C, mul_zero, add_zero,
      map_mul, aeval_C]
    refine mul_ne_zero ?_ ?_
    · exact (Irreducible.separable (minpoly.irreducible hint)).aeval_derivative_ne_zero
        (minpoly.aeval K⟮z⟯ η)
    · rw [Ne, map_eq_zero]
      intro h0; apply aux_sym_2439
      rw [eq_C_of_natDegree_eq_zero h_step_32603, h0, C_0]

end AuxNs3884
theorem AuxNs3884 : valuationAlgHomNormDef := by
  intro p _ F _ _ D z η Φ w δ δ' he h_step_8756 hDz _ _ h_step_38659 hloc hδ aux_sym_5513 hcst
  obtain ⟨φ, hφ⟩ : ∃ φ : F, φ = (δ' z - δ z) / D z := ⟨_, rfl⟩
  refine ⟨φ, ?_⟩
  obtain ⟨e, h_step_49467⟩ : ∃ e : F → F, ∀ g, e g = δ' g - δ g - φ * D g := ⟨_, fun _ => rfl⟩
  have hE : AuxNs3884.aux_sym_1204 (PadicAlgCl p) w (w p) e :=
    { add := fun g h => by
        have aux_sym_8526 : e (g + h) - e g - e h =
            (δ' (g + h) - δ' g - δ' h) - (δ (g + h) - δ g - δ h) := by
          simp only [h_step_49467, map_add]; ring
        rw [aux_sym_8526]; exact w.map_sub_le (aux_sym_5513.add g h) (hδ.add g h)
      mul := fun g h => by
        have aux_sym_8526 : e (g * h) - g * e h - h * e g =
            (δ' (g * h) - g * δ' h - h * δ' g) - (δ (g * h) - g * δ h - h * δ g) := by
          simp only [h_step_49467, Derivation.leibniz, smul_eq_mul]; ring
        rw [aux_sym_8526]; exact w.map_sub_le (aux_sym_5513.mul g h) (hδ.mul g h)
      aux_sym_2745 := fun t => by rw [h_step_49467, hcst t, sub_self, Derivation.map_algebraMap, mul_zero,
        sub_zero] }
  have h_step_7548 : e z = 0 := by rw [h_step_49467, hφ, div_mul_cancel₀ _ hDz, sub_self]
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → F, x = ![z, algebraMap (PadicAlgCl p) F 0 / z, η] := ⟨_, rfl⟩
  have aux_sym_10468 : ∀ m, ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
    intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  have h_step_50060 : ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff 0‖ = 1 := by simp
  have hI : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      w (MvPolynomial.aeval x A) ≤ 1 := fun A hA =>
    hloc _ ⟨A, 1, hA, aux_sym_10468, h_step_50060, by rw [hx, map_one, div_one]⟩
  have hxe : ∀ n, e (x n) = MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) (PadicAlgCl p))) *
        e (x 2) := by
    intro n; fin_cases n <;> simp [hx, h_step_7548, MvPolynomial.pderiv_X, hE.aux_sym_256]
  have hx1 : ∀ n, w (MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) (PadicAlgCl p)))) ≤ 1 := by
    intro n; fin_cases n <;> simp [MvPolynomial.pderiv_X]
  have hxw : ∀ n, w (x n) ≤ 1 := by
    intro n
    have := hI (MvPolynomial.X n) (fun m => by rw [MvPolynomial.coeff_X']; split_ifs <;> simp)
    rwa [MvPolynomial.aeval_X] at this
  have hx2 : x 2 = η := by rw [hx]; rfl
  have hzw : w z ≤ 1 := by have := hxw 0; rwa [hx] at this
  have chain := hE.aux_decl_49 x hI hxe hx1 hxw
  set U := MvPolynomial.aeval x (MvPolynomial.pderiv 2 Φ) with hU
  have h1 : w (e η - U * e η) ≤ w p := by
    have := (chain Φ he.int).1
    rwa [show MvPolynomial.aeval x Φ = η by rw [hx]; exact he.root.symm, hx2] at this
  have hUne : 1 - U ≠ 0 := by
    have aux_sym_5102 := he.root
    rw [map_zero, zero_div] at aux_sym_5102
    have h_step_26215 := he.least
    rw [map_zero, zero_div] at h_step_26215
    have := AuxNs3884.mvpoly_aeval_ne_zero_of_valuation_lem w z η Φ h_step_38659 he.gen he.one aux_sym_5102 h_step_26215
    rwa [hU, hx, map_zero, zero_div]
  have hBint : ∀ m, ‖(1 - MvPolynomial.pderiv 2 Φ).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_pderiv, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (aux_sym_10468 m) ?_)
    rw [norm_neg, norm_mul]
    have h2 : ‖((m 2 : PadicAlgCl p) + 1)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m 2 + 1)
      push_cast at this; exact this
    calc _ ≤ 1 * 1 := mul_le_mul (he.int _) h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hB0 : ‖(1 - MvPolynomial.pderiv 2 Φ).coeff 0‖ = 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_pderiv, sub_eq_add_neg]
    simp only [MvPolynomial.coeff_zero_one, zero_add, Finsupp.coe_zero, Pi.zero_apply,
      CharP.cast_eq_zero, mul_one]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_one, norm_neg]
    · exact max_eq_left he.one.le
    · rw [norm_one, norm_neg]; exact he.one.ne'
  have hUinv : w (1 - U)⁻¹ ≤ 1 := by
    refine hloc _ ⟨1, 1 - MvPolynomial.pderiv 2 Φ, aux_sym_10468, hBint, hB0, ?_⟩
    rw [map_one, map_sub, map_one, one_div, hU, hx]
  have h_step_6934 : w (e η) ≤ w p := by
    have aux_sym_8526 : e η = (1 - U)⁻¹ * (e η - U * e η) := by
      rw [show e η - U * e η = (1 - U) * e η by ring, inv_mul_cancel_left₀ hUne]
    rw [aux_sym_8526, map_mul]
    calc _ ≤ 1 * w p := mul_le_mul' hUinv h1
      _ = w p := one_mul _
  have h_step_41736 : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      w (e (MvPolynomial.aeval x A)) ≤ w p := by
    intro A hA
    obtain ⟨c1, c2⟩ := chain A hA
    have aux_sym_8526 : e (MvPolynomial.aeval x A) =
        (e (MvPolynomial.aeval x A) - MvPolynomial.aeval x (MvPolynomial.pderiv 2 A) * e (x 2)) +
          MvPolynomial.aeval x (MvPolynomial.pderiv 2 A) * e (x 2) := by ring
    rw [aux_sym_8526]
    refine w.map_add_le c1 ?_
    rw [map_mul, hx2]
    calc _ ≤ 1 * w p := mul_le_mul' c2 h_step_6934
      _ = w p := one_mul _
  have h_step_16804 : ∀ u ∈ aux_decl_367 z (0 : PadicAlgCl p) η, w (e u) ≤ w p := by
    rintro u ⟨A, B, hA, hB, h_step_35633, rfl⟩
    rw [← hx]
    by_cases h_step_37778 : MvPolynomial.aeval x B = 0
    · rw [h_step_37778, div_zero, hE.aux_sym_256, Valuation.map_zero]; exact zero_le
    have h_step_54308 : w (MvPolynomial.aeval x B) ≠ 0 := (Valuation.ne_zero_iff w).2 h_step_37778
    have hwB : w (MvPolynomial.aeval x B) = 1 := by
      refine le_antisymm (hI B hB) ?_
      have := hloc _ ⟨1, B, aux_sym_10468, hB, h_step_35633, rfl⟩
      rw [← hx, map_one, one_div, map_inv₀] at this
      calc 1 = w (MvPolynomial.aeval x B) * (w (MvPolynomial.aeval x B))⁻¹ :=
            (mul_inv_cancel₀ h_step_54308).symm
        _ ≤ w (MvPolynomial.aeval x B) * 1 := mul_le_mul_right this _
        _ = _ := mul_one _
    have hu1 : w (MvPolynomial.aeval x A / MvPolynomial.aeval x B) ≤ 1 :=
      hloc _ ⟨A, B, hA, hB, h_step_35633, by rw [hx]⟩
    have e1 := hE.mul (MvPolynomial.aeval x A / MvPolynomial.aeval x B) (MvPolynomial.aeval x B)
    rw [div_mul_cancel₀ _ h_step_37778] at e1
    set u := MvPolynomial.aeval x A / MvPolynomial.aeval x B
    set b := MvPolynomial.aeval x B
    have aux_sym_8526 : b * e u = e (MvPolynomial.aeval x A) - u * e b -
        (e (MvPolynomial.aeval x A) - u * e b - b * e u) := by ring
    have key : w (b * e u) ≤ w p := by
      rw [aux_sym_8526]
      refine w.map_sub_le (w.map_sub_le (h_step_41736 A hA) ?_) ?_
      · rw [map_mul]
        calc _ ≤ 1 * w p := mul_le_mul' hu1 (h_step_41736 B hB)
          _ = w p := one_mul _
      · calc _ ≤ w p * (w u * w b) := e1
          _ ≤ w p * (1 * 1) := mul_le_mul_right (mul_le_mul' hu1 hwB.le) _
          _ = w p := by rw [mul_one, mul_one]
    rwa [map_mul, hwB, one_mul] at key
  intro g
  rw [← h_step_49467]
  by_cases hg : g = 0
  · rw [hg, hE.aux_sym_256, Valuation.map_zero]; exact zero_le
  obtain ⟨P, Q, -, hP, hQ, hu, hu'⟩ := h_step_8756 g hg
  have hPz : aeval z P ≠ 0 := fun h => he.free ⟨P, hP, h⟩
  have hQz : aeval z Q ≠ 0 := fun h => he.free ⟨Q, hQ, h⟩
  have aux_sym_8159 : ∀ R : (PadicAlgCl p)[X], w (e (aeval z R)) ≤ w p * w (aeval z R) := fun R => by
    rw [h_step_38659 R]; exact hE.aux_decl_80 hzw h_step_7548 R
  have hR := hE.aux_decl_448 hQz (aux_sym_8159 P) (aux_sym_8159 Q)
  have h_step_8547 := h_step_16804 _ hu
  have h_step_51087 := hloc _ hu
  have h_step_49253 := hloc _ hu'
  have hu0 : g * aeval z Q / aeval z P ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have hgu : g = g * aeval z Q / aeval z P * (aeval z P / aeval z Q) := by
    field_simp
  have hinv : aeval z P / (g * aeval z Q) = (g * aeval z Q / aeval z P)⁻¹ := (inv_div _ _).symm
  rw [hinv, map_inv₀] at h_step_49253
  generalize g * aeval z Q / aeval z P = u at hgu h_step_8547 h_step_51087 h_step_49253 hu0
  generalize aeval z P / aeval z Q = r at hgu hR
  have h_step_50543 : w u ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have hwu : w u = 1 := by
    refine le_antisymm h_step_51087 ?_
    calc 1 = w u * (w u)⁻¹ := (mul_inv_cancel₀ h_step_50543).symm
      _ ≤ w u * 1 := mul_le_mul_right h_step_49253 _
      _ = w u := mul_one _
  subst hgu
  have e1 := hE.mul u r
  have aux_sym_8526 : e (u * r) = (e (u * r) - u * e r - r * e u) + u * e r + r * e u := by ring
  rw [aux_sym_8526, map_mul w u r, hwu, one_mul]
  rw [hwu, one_mul] at e1
  refine w.map_add_le (w.map_add_le e1 ?_) ?_
  · rw [map_mul, hwu, one_mul]; exact hR
  · rw [map_mul, mul_comm]; exact mul_le_mul' h_step_8547 le_rfl

end aux_sym_5167.AuxNs899
