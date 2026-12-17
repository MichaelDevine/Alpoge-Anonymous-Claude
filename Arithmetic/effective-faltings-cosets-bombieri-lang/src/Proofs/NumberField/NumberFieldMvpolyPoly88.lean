module

public import Proofs.NumberField.NumberFieldMvpolyPoly91
public import Proofs.Polynomial.Poly6
public import Mathlib.Algebra.Polynomial.Homogenize

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open MvPolynomial AuxNs5658 AuxNs477 aux_sym_5167.V.aux_sym_7037

variable {F : Type} [Field F]

private lemma aeval_of_poly_lem_4 {d : ℕ} (f : AuxNs5658 F d) {c : Fin 2 → Polynomial F}
    {k : Fin 2} (hc : c k = 1) : IsCoprime (aeval c (f.form 0)) (aeval c (f.form 1)) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) _ _).2
    fun a => ?_
  by_contra! h
  have h0 := f.aux_sym_9625 (fun i => Polynomial.aeval a (c i)) fun e => by
    fin_cases e
    · simpa [comp_aeval_apply] using h.1
    · simpa [comp_aeval_apply] using h.2
  simpa [hc] using congrFun h0 k

open Polynomial in
private theorem poly_le_lem_94 {A B : F[X]} {n : ℕ} (hA : A.natDegree ≤ n)
    (hB : B.natDegree ≤ n) (h : IsCoprime A B) :
    ∃ u v : F[X], u.natDegree ≤ n - 1 ∧ v.natDegree ≤ n - 1 ∧ u * A + v * B = 1 := by
  rcases Nat.eq_zero_or_pos (max A.natDegree B.natDegree) with h0 | hn
  · have h_step_37854 : A.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_left _ _)
    have hB0 : B.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_right _ _)
    obtain ⟨u₀, v₀, huv⟩ := h
    rw [eq_C_of_natDegree_eq_zero h_step_37854, eq_C_of_natDegree_eq_zero hB0] at huv ⊢
    refine ⟨C (u₀.coeff 0), C (v₀.coeff 0), by simp, by simp, ?_⟩
    have h₀ := congr_arg (coeff · 0) huv
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_one_zero] at h₀
    rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add, h₀, Polynomial.C_1]
  · obtain ⟨u, v, huv, hu, aux_sym_6589⟩ := AuxNs3019.AuxNs3904.aux_lem_1577 F A B _ h hn rfl
    have := max_le hA hB
    exact ⟨u, v, hu.trans (by omega), aux_sym_6589.trans (by omega), huv⟩

variable [NumberField F]

private theorem poly_lem_74 (g : ℕ) : AuxNs3725 g (1 : Polynomial F) :=
  ⟨by simp, fun k => by rw [Polynomial.coeff_one]; split_ifs <;> simp⟩

private theorem AuxNs4359.of_mvpoly_lem_157 {b : ℕ} {P : MvPolynomial (Fin 2) F}
    (h : AuxNs4359 b P) : AuxNs4359 b (rename (Equiv.swap 0 1) P) := by
  refine ⟨(totalDegree_rename_le _ P).trans h.1, fun m => ?_⟩
  by_cases hm : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (Equiv.swap (0 : Fin 2) 1) = m
  · obtain ⟨u, rfl⟩ := hm
    rw [coeff_rename_mapDomain _ (Equiv.injective _)]
    exact h.2 u
  · rw [coeff_rename_eq_zero _ _ _ fun u hu => (hm ⟨u, hu⟩).elim, aux_sym_2091]
    exact Nat.cast_nonneg b

private theorem of_poly_lem_66 {b n : ℕ} {u : Polynomial F} (hn : n ≤ b)
    (hu : AuxNs3725 b u) : AuxNs4359 b (u.homogenize n) := by
  refine ⟨(Polynomial.isHomogeneous_homogenize u).totalDegree_le.trans hn, fun m => ?_⟩
  rw [Polynomial.coeff_homogenize]
  split_ifs
  · exact hu.2 _
  · rw [aux_sym_2091]
    exact Nat.cast_nonneg b

private theorem mvpoly_sum_eq_lem_19 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hD : numberFieldMvpolyDef_8)
    (hC : numberFieldPolyDef_17 G) {g d : ℕ} (f : AuxNs5658 F d) (hf : numberFieldDef_44 g f) :
    ∃ q : Fin 2 → MvPolynomial (Fin 2) F,
      (∀ j, (q j).IsHomogeneous (d - 1) ∧ AuxNs4359 (G g) (q j)) ∧
        ∑ j, q j * f.form j = X 1 ^ (d - 1 + d) := by
  have hA := hD g d F (f.form 0) (f.homogeneous 0) (hf.2 0)
  have hB := hD g d F (f.form 1) (f.homogeneous 1) (hf.2 1)
  obtain ⟨u₀, v₀, h_step_22970, hv₀, h₀⟩ := poly_le_lem_94
    (poly_le_of_mvpoly_lem_8 (f.homogeneous 0)) (poly_le_of_mvpoly_lem_8 (f.homogeneous 1))
    (aeval_of_poly_lem_4 f (c := ![Polynomial.X, 1]) (k := 1) rfl)
  obtain ⟨u, v, hu, aux_sym_6589, aux_sym_1520, hvb, huv⟩ :=
    hC g (d - 1) F _ _ 1 (by have := hf.1; omega) hA hB (poly_lem_74 g) ⟨u₀, v₀, h_step_22970, hv₀, h₀⟩
  have hn : d - 1 ≤ G g := by have := hf.1; have := hG.aux_sym_117 g; omega
  refine ⟨![u.homogenize (d - 1), v.homogenize (d - 1)], fun j => ?_, ?_⟩
  · fin_cases j
    · exact ⟨Polynomial.isHomogeneous_homogenize u, of_poly_lem_66 hn aux_sym_1520⟩
    · exact ⟨Polynomial.isHomogeneous_homogenize v, of_poly_lem_66 hn hvb⟩
  have h₁ : (X 1 : MvPolynomial (Fin 2) F) ^ (d - 1 + d) =
      (u * aux_sym_8476 (f.form 0) + v * aux_sym_8476 (f.form 1)).homogenize (d - 1 + d) := by
    rw [huv, Polynomial.homogenize_one]
  rw [h₁, eq_comm]
  refine Polynomial.homogenize_eq_of_isHomogeneous ?_ ?_
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ((Polynomial.isHomogeneous_homogenize u).mul (f.homogeneous 0)).add
      ((Polynomial.isHomogeneous_homogenize v).mul (f.homogeneous 1))
  · simp [Fin.sum_univ_two, Polynomial.aeval_homogenize_X_one _ hu,
      Polynomial.aeval_homogenize_X_one _ aux_sym_6589, aux_sym_8476]

theorem aux_lem_20262 : auxDef_2444 := by
  intro G G' hL hD hC g F _ _ d f _ hf
  have hG (b : ℕ) : G b ≤ G' b := hL.le (i := 1) le_rfl (by norm_num)
  have hσ (P : MvPolynomial (Fin 2) F) :
      rename (Equiv.swap 0 1) (rename (Equiv.swap 0 1) P) = P := by
    rw [rename_rename]
    convert rename_id_apply P
    ext i
    simp
  let f' : AuxNs5658 F d :=
    ⟨fun e => rename (Equiv.swap 0 1) (f.form e), fun e => (f.homogeneous e).rename_isHomogeneous,
      fun x hx => by
        have h := f.aux_sym_9625 (x ∘ Equiv.swap 0 1) fun e => by simpa [aeval_rename] using hx e
        funext i
        simpa using congrFun h (Equiv.swap 0 1 i)⟩
  obtain ⟨q₁, hq₁, h₁⟩ := mvpoly_sum_eq_lem_19 hL.1 hD hC f hf
  obtain ⟨q₀, hq₀, h₀⟩ := mvpoly_sum_eq_lem_19 hL.1 hD hC f'
    ⟨hf.1, fun e => (hf.2 e).of_mvpoly_lem_157⟩
  refine ⟨fun a => ![fun j => rename (Equiv.swap 0 1) (q₀ j), q₁] a.1 a.2, ?_, fun k => ?_⟩
  · rintro ⟨k, j⟩
    fin_cases k
    · exact ⟨(hq₀ j).1.rename_isHomogeneous, (hq₀ j).2.of_mvpoly_lem_157.mono (hG g)⟩
    · exact ⟨(hq₁ j).1, (hq₁ j).2.mono (hG g)⟩
  · fin_cases k
    · simpa [map_sum, hσ, f'] using congrArg (rename (Equiv.swap 0 1)) h₀
    · simpa using h₁

end AuxNs3019.AuxNs1893
