module
public import Proofs.Derivation.DerivationMatrixDet20
public import Proofs.Topology.CoprimeEventuallyFilterEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.aux_sym_66.AuxNs6074
open Module aux_sym_4157 Filter aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.AuxNs370 aux_sym_5167.V.aux_sym_6479.aux_sym_66 aux_sym_5167.V.aux_sym_6479.aux_sym_66.CoprimeEventuallyNs

section Local
variable {ι : Type} [Fintype ι] {r : ℕ}
open Matrix

theorem aux_le_lem_3382 {a b : ℚ} (ha : a ≤ 1) (aux_sym_989 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb aux_sym_989 zero_le_one).trans_eq (one_mul 1)


theorem det_eq_of_matrix_lem_43 (N : Matrix (Fin r) (Fin r) ℚ) (u : Fin r → ℚ) (k : Fin r) :
    (u ᵥ* N⁻¹) k = (N.updateRow k u).det / N.det := by
  rw [Matrix.inv_def, Matrix.vecMul_smul, ← Matrix.mulVec_transpose, Matrix.adjugate_transpose,
    ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Matrix.updateCol_transpose,
    Matrix.det_transpose, Ring.inverse_eq_inv', div_eq_inv_mul]

theorem matrix_det_ne_zero_lem_31 (w : AbsoluteValue ℚ ℝ) (A : ι → Fin r → ℚ) (hA : 0 < aux_sym_219 w A) :
    ∃ g : Fin r → ι, (Matrix.of fun b a => A (g b) a).det ≠ 0 ∧
      ∀ f, ∃ c : Fin r → ℚ, (∀ k, w (c k) ≤ 1) ∧ ∀ a, A f a = ∑ k, c k * A (g k) a := by
  classical
  have aux_sym_8036 : Nonempty (Fin r → ι) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [aux_sym_219] at hA
  obtain ⟨g, hg⟩ := exists_eq_ciSup_of_finite (f := fun g : Fin r → ι => w (Matrix.of fun b a => A (g b) a).det)
  set N : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun b a => A (g b) a with hN
  have hvol : w N.det = aux_sym_219 w A := hg
  have aux_sym_6395 : N.det ≠ 0 := by
    intro h
    rw [h, map_zero] at hvol
    linarith
  refine ⟨g, aux_sym_6395, fun f => ⟨A f ᵥ* N⁻¹, fun k => ?_, fun a => ?_⟩⟩
  · rw [det_eq_of_matrix_lem_43, map_div₀, div_le_one (w.pos aux_sym_6395), hvol]
    have e : N.updateRow k (A f) = Matrix.of fun b a => A (Function.update g k f b) a := by
      ext b a
      by_cases hb : b = k
      · subst hb; simp
      · simp [Matrix.updateRow_apply, hb, hN]
    rw [e]
    exact le_ciSup (f := fun g : Fin r → ι => w (Matrix.of fun b a => A (g b) a).det) (Finite.bddAbove_range _)
      (Function.update g k f)
  · have e : (A f ᵥ* N⁻¹) ᵥ* N = A f := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.mpr aux_sym_6395), Matrix.vecMul_one]
    conv_lhs => rw [← e]
    simp [Matrix.vecMul, dotProduct, hN]

theorem aux_le_lem_3679 {B : Matrix (Fin r) (Fin r) ℚ} {m : ℝ} (h : ∀ i j, |(B i j : ℝ)| ≤ m) :
    |(B.det : ℝ)| ≤ r.factorial * m ^ r := by
  have e : (B.map (Rat.castHom ℝ)).det = (B.det : ℝ) := ((Rat.castHom ℝ).map_det B).symm
  have := Matrix.det_le (A := B.map (Rat.castHom ℝ)) (abv := AbsoluteValue.abs) (x := m)
    (fun i j => by simpa using h i j)
  rw [e] at this
  simpa [Fintype.card_fin, nsmul_eq_mul] using this

def matrixDetOptionDef (R : Option Nat.Primes → ι → Fin r → ℚ) (ρ : ℝ) (D : ℕ) (M : ℝ) (θ : Fin r → ℚ) :
    Prop :=
  θ ≠ 0 ∧ (∀ w, ∃ (g : Fin r → ι) (c : Fin r → ℚ), (Matrix.of fun b a => R w (g b) a).det ≠ 0 ∧
      (∀ k, aux_sym_5179 w (c k) ≤ w.elim ρ fun _ => 1) ∧ ∀ a, θ a = ∑ k, c k * R w (g k) a) ∧
    ∀ a, ((D : ℚ) * θ a).den = 1 ∧ |(θ a : ℝ)| ≤ r * ρ * M

def matrixDetCardDef_9 (R : Option Nat.Primes → ι → Fin r → ℚ) (ρ : ℝ) (D : ℕ) (M : ℝ)
    (e : Matrix (Fin r) (Fin r) ℚ) (P : ℕ) : Prop :=
  e.det ≠ 0 ∧ (∀ w f a, aux_sym_5179 w (∑ b, R w f b * e b a) ≤ w.elim (r * 3 ^ r / ρ) fun _ => 1) ∧ 0 < P ∧
    (P : ℝ) ≤ (r.factorial * (D * M) ^ r) ^ Fintype.card (Fin r → ι) ∧
    ∀ b a, ((P : ℚ) * e b a).den = 1 ∧ |(e b a : ℝ)| ≤ r * (r.factorial * (D * M) ^ r) * (D * (3 ^ r / ρ))

theorem exists_of_option_lem (aux_sym_7738 : AuxNs1230) (short : matrixDetCardDef_4) (x : ι → Fin r → ℚ)
    (R : Option Nat.Primes → ι → Fin r → ℚ) (h_step_33415 : ∀ w f, R w f = x f ∨ R w f = 0)
    (hR : ∀ w, 0 < aux_sym_219 (aux_sym_195 w) (R w)) {ρ : ℝ} (hρ : 0 < ρ) {D : ℕ} (hD0 : 0 < D)
    (hD : ∀ f a, ((D : ℚ) * x f a).den = 1) {M : ℝ} (hM1 : 1 ≤ M) (hM : ∀ f a, |(x f a : ℝ)| ≤ M) :
    (∃ θ, matrixDetOptionDef R ρ D M θ) ∨ ∃ e P, matrixDetCardDef_9 R ρ D M e P := by
  classical
  choose g hg hc using fun w => matrix_det_ne_zero_lem_31 (aux_sym_195 w) (R w) (hR w)
  have hgx : ∀ w b, R w (g w b) = x (g w b) := by
    intro w b
    rcases h_step_33415 w (g w b) with h | h
    · exact h
    · exact absurd (Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [h]) (hg w)
  set N : Option Nat.Primes → Matrix (Fin r) (Fin r) ℚ := fun w => Matrix.of fun b a => R w (g w b) a with hN
  have h_step_21100 : ∀ w, N w = Matrix.of fun b a => x (g w b) a := fun w => by ext b a; simp [hN, hgx]
  have hfin : (Set.range fun q : Nat.Primes => N (some q)).Finite :=
    (Set.finite_range fun h : Fin r → ι => Matrix.of fun b a => x (h b) a).subset (by
      rintro _ ⟨q, rfl⟩
      exact ⟨g (some q), (h_step_21100 _).symm⟩)
  have aux_sym_7039 : ∀ w (z : ℚ), aux_sym_195 w z = aux_sym_5179 w z := aux_sym_7738.1
  have hint : ∀ (q : Nat.Primes) (z : ℚ), z.den = 1 → padicNorm q z ≤ 1 := fun q z hz => by
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    rw [← Rat.coe_int_num_of_den_eq_one hz]
    exact padicNorm.of_int _
  have hc1 : ∀ (q : Nat.Primes) (z : ℚ), aux_sym_195 (some q) z ≤ 1 → padicNorm q z ≤ 1 := fun q z hz => by
    rw [aux_sym_7039] at hz
    simp only [aux_sym_5179, Option.elim] at hz
    exact_mod_cast hz
  rcases short (Fin r) (fun q => N (some q)) (N none) ρ hfin (fun q => hg (some q)) (hg none) hρ with
    ⟨θ, h_step_54337, h_step_50054, h_step_14683⟩ | ⟨e, he0, heq, aux_sym_3326⟩
  · left
    have hsum : ∀ w a, θ a = ∑ k, (θ ᵥ* (N w)⁻¹) k * R w (g w k) a := fun w a => by
      have e : (θ ᵥ* (N w)⁻¹) ᵥ* N w = θ := by
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hg w)), Matrix.vecMul_one]
      conv_lhs => rw [← e]
      simp [Matrix.vecMul, dotProduct, hN]
    refine ⟨θ, h_step_54337, fun w => ⟨g w, θ ᵥ* (N w)⁻¹, hg w, fun k => ?_, hsum w⟩, fun a => ⟨?_, ?_⟩⟩
    · rcases w with _ | q
      · simpa [aux_sym_5179] using h_step_14683 k
      · have h1 : padicNorm q ((θ ᵥ* (N (some q))⁻¹) k) ≤ 1 := h_step_50054 q k
        simp only [aux_sym_5179, Option.elim]
        exact_mod_cast h1
    · apply aux_eq_lem_4957
      intro q
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      rw [hsum (some q) a, Finset.mul_sum]
      refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
      rw [mul_left_comm, padicNorm.mul]
      refine aux_le_lem_3382 (h_step_50054 q k) (padicNorm.nonneg _) ?_
      rw [hgx]
      exact hint q _ (hD _ _)
    · rw [hsum none a]
      push_cast
      calc |∑ k, ((θ ᵥ* (N none)⁻¹) k : ℝ) * (R none (g none k) a : ℝ)| ≤ ∑ _k : Fin r, ρ * M := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (h_step_14683 k) (by rw [hgx]; exact hM _ _) (abs_nonneg _) hρ.le
        _ = r * ρ * M := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  · right
    set A : (Fin r → ι) → Matrix (Fin r) (Fin r) ℚ := fun h => Matrix.of fun b a => (D : ℚ) * x (h b) a with hA
    set h_step_47922 : (Fin r → ι) → Matrix (Fin r) (Fin r) ℤ :=
      fun h => Matrix.of fun b a => ((D : ℚ) * x (h b) a).num with h_step_22325
    have aux_sym_5060 : ∀ h, (Int.castRingHom ℚ).mapMatrix (h_step_47922 h) = A h := fun h => by
      ext b a
      simp [hA, h_step_22325, Rat.coe_int_num_of_den_eq_one (hD _ _)]
    have h_step_8530 : ∀ h, (((h_step_47922 h).det : ℤ) : ℚ) = (A h).det := fun h => by
      rw [← aux_sym_5060 h, ← RingHom.map_det]
      rfl
    have hadj : ∀ h b k, ∃ z : ℤ, (A h).adjugate b k = z := fun h b k =>
      ⟨(h_step_47922 h).adjugate b k, by rw [← aux_sym_5060 h, ← RingHom.map_adjugate]; rfl⟩
    have hAN : ∀ w, A (g w) = (D : ℚ) • N w := fun w => by
      ext b a
      simp [hA, h_step_21100]
    have hΔ : ∀ w, (h_step_47922 (g w)).det ≠ 0 := fun w h0 => by
      have e := h_step_8530 (g w)
      rw [h0, hAN, Matrix.det_smul, Int.cast_zero] at e
      exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hD0.ne')) (hg w) e.symm
    have h_step_2030 : ∀ h, (A h).det • e = (A h).adjugate * (A h * e) := fun h => by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    set S := Finset.univ.filter fun h : Fin r → ι => (h_step_47922 h).det ≠ 0 with hS
    set P : ℕ := ∏ h ∈ S, ((h_step_47922 h).det).natAbs with hP
    have hmem : ∀ w, g w ∈ S := fun w => by simp [hS, hΔ w]
    have h_step_574 : ∀ w, P = ((h_step_47922 (g w)).det).natAbs * ∏ h ∈ S.erase (g w), ((h_step_47922 h).det).natAbs := fun w =>
      (Finset.mul_prod_erase S _ (hmem w)).symm
    have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD0
    have h_step_39252 : (1 : ℝ) ≤ D * M := by nlinarith
    have h_step_51502 : ∀ h b a, |((A h b a : ℚ) : ℝ)| ≤ D * M := fun h b a => by
      simp only [hA, Matrix.of_apply]
      push_cast
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
      exact mul_le_mul_of_nonneg_left (hM _ _) (Nat.cast_nonneg _)
    have h_step_49219 : ∀ h, |((h_step_47922 h).det : ℝ)| ≤ r.factorial * (D * M) ^ r := fun h => by
      have := aux_le_lem_3679 (h_step_51502 h)
      rw [← h_step_8530] at this
      simpa using this
    have h_step_4806 : ∀ h b k, |(((A h).adjugate b k : ℚ) : ℝ)| ≤ r.factorial * (D * M) ^ r := fun h b k => by
      rw [Matrix.adjugate_apply]
      refine aux_le_lem_3679 fun i j => ?_
      by_cases hi : i = k
      · subst hi
        rw [Matrix.updateRow_self, Pi.single_apply]
        split_ifs <;> simp <;> linarith
      · rw [Matrix.updateRow_ne hi]
        exact h_step_51502 h i j
    have aux_sym_2568 : (1 : ℝ) ≤ r.factorial * (D * M) ^ r :=
      one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos r)) (one_le_pow₀ h_step_39252)
    refine ⟨e, P, he0, fun w f a => ?_, Finset.prod_pos fun h hh => Int.natAbs_pos.mpr (Finset.mem_filter.mp hh).2,
      ?_, fun b a => ⟨?_, ?_⟩⟩
    · obtain ⟨c, hcb, hcf⟩ := hc w f
      have e1 : ∑ b, R w f b * e b a = ∑ k, c k * (N w * e) k a := by
        simp only [hcf, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, hN, Matrix.of_apply, mul_assoc]
        exact Finset.sum_comm
      rw [e1]
      rcases w with _ | q
      · simp only [aux_sym_5179, Option.elim]
        push_cast
        calc |∑ k, (c k : ℝ) * ((N none * e) k a : ℝ)| ≤ ∑ _k : Fin r, 1 * (3 ^ r / ρ) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
              rw [abs_mul]
              refine mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
              · have := hcb k
                rw [aux_sym_7039] at this
                simpa [aux_sym_5179] using this
              · simpa using aux_sym_3326 k a
          _ = r * 3 ^ r / ρ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      · have : Fact (q : ℕ).Prime := ⟨q.2⟩
        have h2 : padicNorm q (∑ k, c k * (N (some q) * e) k a) ≤ 1 := by
          refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
          rw [padicNorm.mul]
          exact aux_le_lem_3382 (hc1 q _ (hcb k)) (padicNorm.nonneg _) (heq q k a)
        simp only [aux_sym_5179, Option.elim]
        exact_mod_cast h2
    · rw [hP, Nat.cast_prod]
      calc ∏ h ∈ S, (((h_step_47922 h).det.natAbs : ℕ) : ℝ) ≤ ∏ _h ∈ S, ((r.factorial : ℝ) * (D * M) ^ r) :=
            Finset.prod_le_prod₀ (fun h _ => Nat.cast_nonneg _) fun h _ => by
              rw [Nat.cast_natAbs, Int.cast_abs]
              exact h_step_49219 h
        _ ≤ _ := by
            rw [Finset.prod_const]
            exact pow_le_pow_right₀ aux_sym_2568 (Finset.card_le_univ _)
    · apply aux_eq_lem_4957
      intro q
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have h1 : padicNorm q (((h_step_47922 (g (some q))).det : ℚ) * e b a) ≤ 1 := by
        have h3 := congrFun (congrFun (h_step_2030 (g (some q))) b) a
        rw [Matrix.smul_apply, smul_eq_mul, ← h_step_8530] at h3
        rw [h3, Matrix.mul_apply]
        refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
        rw [padicNorm.mul]
        obtain ⟨z, hz⟩ := hadj (g (some q)) b k
        refine aux_le_lem_3382 (by rw [hz]; exact padicNorm.of_int z) (padicNorm.nonneg _) ?_
        rw [hAN, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, padicNorm.mul]
        exact aux_le_lem_3382 (padicNorm.of_nat _) (padicNorm.nonneg _) (heq q k a)
      have habs : padicNorm q ((((h_step_47922 (g (some q))).det.natAbs : ℕ) : ℚ)) =
          padicNorm q ((h_step_47922 (g (some q))).det : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        rcases abs_choice ((h_step_47922 (g (some q))).det : ℚ) with h | h <;> rw [h]
        exact padicNorm.neg _
      have e2 : (P : ℚ) * e b a = ((∏ h ∈ S.erase (g (some q)), ((h_step_47922 h).det).natAbs : ℕ) : ℚ) *
          ((((h_step_47922 (g (some q))).det.natAbs : ℕ) : ℚ) * e b a) := by
        rw [h_step_574 (some q), Nat.cast_mul]
        ring
      rw [e2, padicNorm.mul, padicNorm.mul, habs, ← padicNorm.mul]
      exact aux_le_lem_3382 (padicNorm.of_nat _) (padicNorm.nonneg _) h1
    · have hz : (1 : ℝ) ≤ |(((h_step_47922 (g none)).det : ℚ) : ℝ)| := by
        have h4 : (1 : ℝ) ≤ |((h_step_47922 (g none)).det : ℝ)| := by exact_mod_cast Int.one_le_abs (hΔ none)
        simpa using h4
      have h1 := congrFun (congrFun (h_step_2030 (g none)) b) a
      rw [Matrix.smul_apply, smul_eq_mul, ← h_step_8530, Matrix.mul_apply] at h1
      have h2 : |(e b a : ℝ)| ≤ |(((h_step_47922 (g none)).det : ℚ) : ℝ) * (e b a : ℝ)| := by
        rw [abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) hz
      refine h2.trans ?_
      rw [← Rat.cast_mul, h1]
      push_cast
      calc |∑ k, (((A (g none)).adjugate b k : ℚ) : ℝ) * (((A (g none) * e) k a : ℚ) : ℝ)|
          ≤ ∑ _k : Fin r, ((r.factorial : ℝ) * (D * M) ^ r) * (D * (3 ^ r / ρ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            refine mul_le_mul (h_step_4806 _ b k) ?_ (abs_nonneg _) (by linarith)
            rw [hAN, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
            push_cast
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
            exact mul_le_mul_of_nonneg_left (by simpa using aux_sym_3326 k a) (Nat.cast_nonneg _)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring

end Local

end aux_sym_5167.V.aux_sym_6479.aux_sym_66.AuxNs6074

namespace aux_sym_5167.V.aux_sym_6479.aux_sym_66
open Module aux_sym_4157 Filter aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.AuxNs370 aux_sym_5167.V.aux_sym_6479.aux_sym_66.AuxNs6074
  aux_sym_5167.V.aux_sym_6479.aux_sym_66.CoprimeEventuallyNs Matrix

theorem aux_sym_885 : AuxNs6576 := by
  intro values aux_sym_6661 aux_sym_7738 limit short 𝒮 X Φ r v μ hΦ aux_sym_6589 ε hε
  classical
  obtain ⟨aux_sym_10744, -, -, -, -, aux_sym_4604, -, aux_sym_9009⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  set y : Φ → Fin r → 𝒮.𝔸.L := fun f a => derivationDef_54 X v f a with hy
  set xs : ℕ → Φ → Fin r → ℚ := fun i f a => 𝒮.𝔸.val i (y f a) with hxs
  set aux_sym_6930 : ℕ → Option Nat.Primes → Φ → Fin r → ℚ := fun i w => aux_sym_6674 X Φ (derivationDef_54 X v) i w with h_step_33797
  set ρ : ℕ → ℝ := fun i => Real.exp (-μ * 𝒮.J i) with hρ
  set aux_sym_10647 : ℕ → ℕ := fun i => ∏ p : Φ × Fin r, (xs i p.1 p.2).den with h_step_30864
  set aux_sym_9930 : ℕ → ℝ := fun i => 1 + ∑ p : Φ × Fin r, |(xs i p.1 p.2 : ℝ)| with h_step_388
  have aux_sym_7333 : ∀ i, 0 ≤ aux_sym_9930 i := fun i => by simp only [h_step_388]; positivity
  have h_step_22640 : ∀ i, 0 < ρ i := fun i => Real.exp_pos _
  have hD0 : ∀ i, 0 < aux_sym_10647 i := fun i => Finset.prod_pos fun p _ => (xs i p.1 p.2).den_pos
  have h_step_43670 : ∀ p : Φ × Fin r, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (xs i p.1 p.2) ≤ C * 𝒮.J i :=
    fun p => 𝒮.𝔸.bounded (y p.1 p.2)
  have aux_sym_8498 : AuxNs5212 𝒮 fun i => (aux_sym_10647 i : ℝ) := by
    simp only [h_step_30864, Nat.cast_prod]
    exact prod_mem_of_finset_lem_14 _ fun p _ => (of_eventually_lem (h_step_43670 p)).1
  have aux_sym_4872 : AuxNs5212 𝒮 aux_sym_9930 := (aux_lem_1006 1).add (sum_mem_of_finset_lem_39 _ fun p _ => (of_eventually_lem (h_step_43670 p)).2)
  have h_step_9295 : AuxNs5212 𝒮 ρ := exp_lem_58 (-μ)
  have h_step_22434 : AuxNs5212 𝒮 fun i => (3 : ℝ) ^ r / ρ i := by
    have e : (fun i => (3 : ℝ) ^ r / ρ i) = fun i => 3 ^ r * Real.exp (μ * 𝒮.J i) := by
      funext i
      simp only [hρ]
      rw [div_eq_mul_inv, ← Real.exp_neg]
      ring_nf
    rw [e]
    exact (aux_lem_1006 _).mul (exp_lem_58 μ)
  have hvol : ∀ᶠ i in 𝒮.U, ∀ w, 0 < aux_sym_219 (aux_sym_195 w) (aux_sym_6930 i w) :=
    (limit 𝒮 X Φ (Fin r) v r v hΦ aux_sym_6589 aux_sym_6589 rfl).1.mono fun i hi => hi.1
  have hloc : ∀ᶠ i in 𝒮.U, (∃ θ, matrixDetOptionDef (aux_sym_6930 i) (ρ i) (aux_sym_10647 i) (aux_sym_9930 i) θ) ∨
      ∃ e P, matrixDetCardDef_9 (aux_sym_6930 i) (ρ i) (aux_sym_10647 i) (aux_sym_9930 i) e P := by
    refine hvol.mono fun i hi => exists_of_option_lem aux_sym_7738 short (xs i) (aux_sym_6930 i) (fun w f => ?_) hi (h_step_22640 i) (hD0 i)
      (fun f a => aux_eq_lem_11657 (Finset.dvd_prod_of_mem (fun p : Φ × Fin r => (xs i p.1 p.2).den)
        (Finset.mem_univ (f, a))))
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (fun f a => le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
        (f := fun p : Φ × Fin r => |(xs i p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (f, a))))
    by_cases h : X.aux_sym_9047 i w f
    · left
      funext a
      simp [h_step_33797, aux_sym_6674, h, hxs, hy]
    · right
      funext a
      simp [h_step_33797, aux_sym_6674, h]
  have h_step_4656 : ∀ᶠ i in 𝒮.U, ∀ g : Fin r → Φ, (Matrix.of fun b a => xs i (g b) a).det ≠ 0 →
      aux_sym_7846 v (fun k => (g k : X.K)) ≠ 0 := by
    refine ((Filter.eventually_all.2 fun g : Fin r → Φ => aux_sym_9009 (Fin r) (Matrix.of fun b a => y (g b) a)).and
      (aux_sym_10744 0)).mono ?_
    rintro i ⟨hd, hz⟩ g hg hj
    apply hg
    have e1 : (Matrix.of fun b a => y (g b) a).det = X.ι (aux_sym_7846 v fun k => (g k : X.K)) := by
      rw [aux_sym_7846, RingHom.map_det, ← Matrix.det_transpose (X.ι.mapMatrix _)]
      rfl
    rw [hj, map_zero] at e1
    have e2 := hd g
    rw [e1] at e2
    have aux_sym_7858 : (Matrix.of fun b a => xs i (g b) a) = (Matrix.of fun b a => y (g b) a).map (𝒮.𝔸.val i) := by
      ext b a
      rfl
    rw [aux_sym_7858, ← e2]
    simpa using hz
  by_cases hA : ∀ᶠ i in 𝒮.U, ∃ θ, matrixDetOptionDef (aux_sym_6930 i) (ρ i) (aux_sym_10647 i) (aux_sym_9930 i) θ
  · left
    set θs : ℕ → Fin r → ℚ := fun i =>
      if h : ∃ θ, matrixDetOptionDef (aux_sym_6930 i) (ρ i) (aux_sym_10647 i) (aux_sym_9930 i) θ then h.choose else 0 with hθs
    have hspec : ∀ᶠ i in 𝒮.U, matrixDetOptionDef (aux_sym_6930 i) (ρ i) (aux_sym_10647 i) (aux_sym_9930 i) (θs i) :=
      hA.mono fun i hi => by simp only [hθs, hi, ↓reduceDIte]; exact hi.choose_spec
    have hC : ∀ a, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (θs i a) ≤ C * 𝒮.J i := fun a =>
      eventually_le_lem_40 (P := aux_sym_10647) (B := fun i => r * ρ i * aux_sym_9930 i)
        (aux_sym_8498.mul ((aux_lem_1006 1).add (((aux_lem_1006 r).mul h_step_9295).mul aux_sym_4872)))
        (hspec.mono fun i hi => ⟨hD0 i, (hi.2.2 a).1, (hi.2.2 a).2⟩)
    choose C hC using hC
    choose Θ hΘ using fun a => 𝒮.𝔸.complete (fun i => θs i a) (C a) (hC a)
    refine ⟨Θ, fun h0 => ?_, ?_⟩
    · obtain ⟨i, hi, h_step_27300, hzi⟩ := (hspec.and ((Filter.eventually_all.2 hΘ).and (aux_sym_10744 0))).exists
      apply hi.1
      funext a
      rw [← h_step_27300 a, h0]
      simpa using hzi
    · filter_upwards [hspec, h_step_4656, Filter.eventually_all.2 hΘ] with i hi hj h_step_27300
      intro w
      obtain ⟨g, c, aux_sym_6395, hcb, hsum⟩ := hi.2.1 w
      have aux_sym_3246 : ∀ k, X.aux_sym_9047 i w (g k) := fun k => by
        by_contra hk
        exact aux_sym_6395 (Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [h_step_33797, aux_sym_6674, hk])
      have aux_sym_10077 : ∀ k a, aux_sym_6930 i w (g k) a = xs i (g k) a := fun k a => by simp [h_step_33797, aux_sym_6674, aux_sym_3246 k, hxs, hy]
      have h_step_47478 : (Matrix.of fun b a => aux_sym_6930 i w (g b) a) = Matrix.of fun b a => xs i (g b) a := by
        ext b a
        exact aux_sym_10077 b a
      refine ⟨fun k => g k, c, fun k => ⟨(g k).2, aux_sym_3246 k, hcb k⟩, hj g (h_step_47478 ▸ aux_sym_6395), fun a => ?_⟩
      rw [h_step_27300 a, hsum a]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [aux_sym_10077]
      rfl
  · right
    have hB : ∀ᶠ i in 𝒮.U, ∃ e P, matrixDetCardDef_9 (aux_sym_6930 i) (ρ i) (aux_sym_10647 i) (aux_sym_9930 i) e P :=
      (hloc.and (Ultrafilter.eventually_not.2 hA)).mono fun i hi => hi.1.resolve_left hi.2
    set aux_sym_4847 : ℕ → Matrix (Fin r) (Fin r) ℚ := fun i =>
      if h : ∃ e P, matrixDetCardDef_9 (aux_sym_6930 i) (ρ i) (aux_sym_10647 i) (aux_sym_9930 i) e P then h.choose else 0 with aux_sym_2136
    set Ps : ℕ → ℕ := fun i =>
      if h : ∃ e P, matrixDetCardDef_9 (aux_sym_6930 i) (ρ i) (aux_sym_10647 i) (aux_sym_9930 i) e P then h.choose_spec.choose else 0 with hPs
    have hspec : ∀ᶠ i in 𝒮.U, matrixDetCardDef_9 (aux_sym_6930 i) (ρ i) (aux_sym_10647 i) (aux_sym_9930 i) (aux_sym_4847 i) (Ps i) :=
      hB.mono fun i hi => by simp only [aux_sym_2136, hPs, hi, ↓reduceDIte]; exact hi.choose_spec.choose_spec
    have aux_sym_410 : AuxNs5212 𝒮 fun i => (r.factorial : ℝ) * (aux_sym_10647 i * aux_sym_9930 i) ^ r := (aux_lem_1006 _).mul ((aux_sym_8498.mul aux_sym_4872).pow r)
    have h_step_46861 : AuxNs5212 𝒮 fun i => ((r.factorial : ℝ) * (aux_sym_10647 i * aux_sym_9930 i) ^ r) ^ Fintype.card (Fin r → Φ) := aux_sym_410.pow _
    have h_step_39198 : AuxNs5212 𝒮 fun i => (r : ℝ) * ((r.factorial : ℝ) * (aux_sym_10647 i * aux_sym_9930 i) ^ r) * (aux_sym_10647 i * (3 ^ r / ρ i)) :=
      ((aux_lem_1006 _).mul aux_sym_410).mul (aux_sym_8498.mul h_step_22434)
    have hC : ∀ b a, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (aux_sym_4847 i b a) ≤ C * 𝒮.J i := fun b a =>
      eventually_le_lem_40 (P := Ps)
        (B := fun i => (r : ℝ) * ((r.factorial : ℝ) * (aux_sym_10647 i * aux_sym_9930 i) ^ r) * (aux_sym_10647 i * (3 ^ r / ρ i)))
        ((h_step_46861.mul ((aux_lem_1006 1).add h_step_39198)).mono (hspec.mono fun i hi => by
          have h0 := aux_sym_7333 i
          have h1 := h_step_22640 i
          have h2 : 0 ≤ (r : ℝ) * ((r.factorial : ℝ) * (aux_sym_10647 i * aux_sym_9930 i) ^ r) * (aux_sym_10647 i * (3 ^ r / ρ i)) := by
            positivity
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right hi.2.2.2.1 (by linarith)))
        (hspec.mono fun i hi => ⟨hi.2.2.1, (hi.2.2.2.2 b a).1, (hi.2.2.2.2 b a).2⟩)
    choose C hC using hC
    choose E hE using fun b a => 𝒮.𝔸.complete (fun i => aux_sym_4847 i b a) (C b a) (hC b a)
    set eL : Matrix (Fin r) (Fin r) 𝒮.𝔸.L := Matrix.of fun a b => E b a with h_step_47537
    have h_step_53596 : ∀ᶠ i in 𝒮.U, ∀ b a, 𝒮.𝔸.val i (E b a) = aux_sym_4847 i b a :=
      Filter.eventually_all.2 fun b => Filter.eventually_all.2 fun a => hE b a
    refine ⟨eL, fun h0 => ?_, fun a => ?_⟩
    · obtain ⟨i, hi, h_step_24411, hd, hz⟩ := (hspec.and (h_step_53596.and ((aux_sym_9009 (Fin r) eL).and (aux_sym_10744 0)))).exists
      apply hi.1
      have e1 : eL.map (𝒮.𝔸.val i) = (aux_sym_4847 i)ᵀ := by
        ext a b
        simp [h_step_47537, h_step_24411]
      rw [h0, e1, Matrix.det_transpose] at hd
      rw [← hd]
      simpa using hz
    · have h_step_34892 : ∀ᶠ i in 𝒮.U, (r : ℝ) * 3 ^ r ≤ Real.exp (ε * 𝒮.J i) :=
        (Real.tendsto_exp_atTop.comp (𝒮.tendsto.const_mul_atTop hε)).eventually (eventually_ge_atTop _)
      have aux_sym_8385 : ∀ᶠ i in 𝒮.U, ∀ f : Φ,
          𝒮.𝔸.val i ((eL *ᵥ X.aux_sym_7139 v f) a) = ∑ b, 𝒮.𝔸.val i (E b a) * xs i f b := by
        refine (Filter.eventually_all.2 fun f : Φ => (aux_sym_4604 (Fin r) Finset.univ fun b => eL a b * X.aux_sym_7139 v f b).and
          (Filter.eventually_all.2 fun b => 𝒮.𝔸.val_mul (eL a b) (X.aux_sym_7139 v f b))).mono fun i hi f => ?_
        simp only [Matrix.mulVec, dotProduct]
        rw [(hi f).1.1]
        exact Finset.sum_congr rfl fun b _ => (hi f).2 b
      filter_upwards [hspec, h_step_53596, h_step_34892, aux_sym_8385] with i hi h_step_24411 h_step_29876 h_step_497
      intro w f hf aux_sym_8854
      rw [h_step_497 ⟨f, hf⟩]
      have e1 : ∑ b, 𝒮.𝔸.val i (E b a) * xs i ⟨f, hf⟩ b = ∑ b, aux_sym_6930 i w ⟨f, hf⟩ b * aux_sym_4847 i b a := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [h_step_24411, mul_comm]
        congr 1
        simp [h_step_33797, aux_sym_6674, aux_sym_8854, hxs, hy]
      rw [e1]
      refine (hi.2.1 w ⟨f, hf⟩ a).trans ?_
      rcases w with _ | q
      · have e2 : (r : ℝ) * 3 ^ r / ρ i = r * 3 ^ r * Real.exp (μ * 𝒮.J i) := by
          simp only [hρ]
          rw [div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
        simp only [Option.elim]
        rw [e2, add_mul, Real.exp_add, mul_comm (Real.exp (μ * 𝒮.J i))]
        exact mul_le_mul_of_nonneg_right h_step_29876 (Real.exp_pos _).le
      · exact le_rfl

end aux_sym_5167.V.aux_sym_6479.aux_sym_66
