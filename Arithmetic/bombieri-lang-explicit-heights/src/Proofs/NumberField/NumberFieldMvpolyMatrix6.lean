module
public import Proofs.NumberField.NumberFieldComputableCard2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_349
open MvPolynomial NumberField
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex aux_lem_6415)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def AuxNs2788 (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def aux_sym_5701 (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem mvpoly_lem_207 (x : σ) : AuxNs2788 (X x : MvPolynomial σ ℤ) 1 := ⟨⟨_, rfl⟩, by simp⟩
theorem mvpoly_lem_231 : AuxNs2788 (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem AuxNs2788.mono (hf : AuxNs2788 f n) (h : n ≤ n') : AuxNs2788 f n' := ⟨hf.1, hf.2.trans h⟩
theorem AuxNs2788.mul (hf : AuxNs2788 f n) (hg : AuxNs2788 g n') : AuxNs2788 (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem AuxNs2788.pow (hf : AuxNs2788 f n) (e : ℕ) : AuxNs2788 (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact mvpoly_lem_231
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem card_prod_mem_of_mvpoly_lem_4 {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ t, AuxNs2788 (F i) n) :
    AuxNs2788 (∏ i ∈ t, F i) (t.card * n) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact mvpoly_lem_231
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem AuxNs2788.aux_sym_2926 (hf : AuxNs2788 f n) (h : n ≤ n') : aux_sym_5701 f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem aux_sym_5701.aux_sym_60 (hf : aux_sym_5701 f n c) (hg : aux_sym_5701 g n c') : aux_sym_5701 (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem aux_sym_5701.mono (hf : aux_sym_5701 f n c) (h : c ≤ c') : aux_sym_5701 f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

theorem aux_lem_15628 {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) : AuxNs2788 (aux_sym_9569 r v) ((r ^ 2 + 1) * r ^ 2) := by
  have := card_prod_mem_of_mvpoly_lem_4 (n := r ^ 2) Finset.univ (F := fun j => (X (AuxStruct24.u v j) : MvPolynomial (AuxStruct24 r) ℤ) ^ ex r j)
    fun j _ => ((mvpoly_lem_207 _).pow _).mono (by rw [mul_one]; exact (aux_lem_6415 hr j).2)
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem aux_lem_25195 {r : ℕ} (hr : 1 ≤ r) : AuxNs2788 (aux_sym_5421 r) (3 * ((r ^ 2 + 1) * r ^ 2)) := by
  have := card_prod_mem_of_mvpoly_lem_4 (n := (r ^ 2 + 1) * r ^ 2) Finset.univ
    (F := fun v : Fin 3 => ∏ j, (X (AuxStruct24.u v j) : MvPolynomial (AuxStruct24 r) ℤ) ^ (ex r j - 1)) fun v _ => by
      have := card_prod_mem_of_mvpoly_lem_4 (n := r ^ 2) Finset.univ
        (F := fun j => (X (AuxStruct24.u v j) : MvPolynomial (AuxStruct24 r) ℤ) ^ (ex r j - 1))
        fun j _ => ((mvpoly_lem_207 _).pow _).mono (by rw [mul_one]; exact (Nat.sub_le _ _).trans (aux_lem_6415 hr j).2)
      rwa [Finset.card_univ, Fintype.card_fin] at this
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem aux_lem_13069 {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) : aux_sym_5701 (rel r i) (6 * r ^ 4) 3 := by
  have hr1 : 1 ≤ r := by omega
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by nlinarith
  have hP : (r ^ 2 + 1) * r ^ 2 = r ^ 4 + r ^ 2 := by ring
  have aux_sym_9569 := fun v => hP ▸ aux_lem_15628 hr1 v
  have aux_sym_10007 := hP ▸ aux_lem_25195 hr1
  have x := fun y : AuxStruct24 r => mvpoly_lem_207 y
  have aux_sym_7898 := fun y : AuxStruct24 r => (x y).aux_sym_2926 (n' := 6 * r ^ 4) (by omega)
  fin_cases i
  · have := ((aux_sym_7898 AuxStruct24.aux_decl_275).aux_sym_60 (((aux_sym_9569 0).mul ((aux_sym_9569 2).mul (x (AuxStruct24.q 1)))).aux_sym_2926 (by omega))).aux_sym_60
      (((aux_sym_9569 0).mul ((((x AuxStruct24.aux_sym_246).pow r).mul (aux_sym_9569 1)).mul (x (AuxStruct24.q 2)))).aux_sym_2926 (by omega))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · have := (aux_sym_7898 AuxStruct24.aux_sym_3389).aux_sym_60 ((((aux_sym_9569 1).mul ((aux_sym_9569 2).mul (x (AuxStruct24.q 0)))).aux_sym_2926 (n' := 6 * r ^ 4) (by omega)).aux_sym_60
      (((aux_sym_9569 1).mul ((((x AuxStruct24.aux_decl_274).pow r).mul (aux_sym_9569 0)).mul (x (AuxStruct24.q 2)))).aux_sym_2926 (by omega)))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · exact ((aux_sym_7898 AuxStruct24.a).aux_sym_60 ((((x AuxStruct24.aux_decl_274).pow r).mul (x AuxStruct24.aux_decl_275)).aux_sym_2926 (by omega))).mono (by norm_num)
  · exact ((aux_sym_7898 AuxStruct24.b).aux_sym_60 ((((x AuxStruct24.aux_sym_246).pow r).mul (x AuxStruct24.aux_sym_3389)).aux_sym_2926 (by omega))).mono (by norm_num)
  · have := ((aux_sym_7898 AuxStruct24.c).aux_sym_60 (aux_sym_7898 AuxStruct24.a)).aux_sym_60 (aux_sym_7898 AuxStruct24.b)
    rw [sub_sub] at this
    exact this
  · have := ((aux_sym_7898 AuxStruct24.m).aux_sym_60 (((x AuxStruct24.s).mul (x AuxStruct24.b)).aux_sym_2926 (by omega))).aux_sym_60 (((x AuxStruct24.t).mul (x AuxStruct24.a)).aux_sym_2926 (by omega))
    rw [sub_sub] at this
    exact this
  · exact ((aux_sym_7898 AuxStruct24.aux_sym_18).aux_sym_60 (aux_sym_10007.aux_sym_2926 (by omega))).mono (by norm_num)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_8466 (x : 𝓞 F) : 0 ≤ aux_sym_2211 x := Real.log_nonneg (le_max_left _ _)
theorem aux_le_lem_8631 (x : ℤ) : 0 ≤ aux_sym_17 x := Real.log_nonneg (le_max_left _ _)
theorem aux_le_lem_4573 (F : Type) [Field F] [NumberField F] : 1 ≤ aux_sym_7133 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold aux_sym_7133
  linarith

theorem aux_le_lem_3195 (x y : ℤ) : aux_sym_17 (x * y) ≤ aux_sym_17 x + aux_sym_17 y := by
  unfold aux_sym_17
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem finrank_norm_le_lem_2 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem finrank_norm_le_lem (x : 𝓞 F) : aux_sym_17 (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * aux_sym_2211 x := by
  unfold aux_sym_17 aux_sym_2211
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ((finrank_norm_le_lem_2 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem aux_lem_18970 {c : ℤ} (hc : |c| ≤ 3) : aux_sym_2211 (c : 𝓞 F) ≤ 2 := by
  have h1 : house (((c : 𝓞 F)) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : (canonicalEmbedding F (((c : 𝓞 F)) : F)) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house (((c : 𝓞 F)) : F)) by positivity)
  have h3 : max 1 (house (((c : 𝓞 F)) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold aux_sym_2211
  linarith
end Field

end aux_sym_5167.aux_sym_349
