module
public import Proofs.NumberField.NumberFieldPolyMatrix19
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation65

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

namespace NumberFieldDerivationNs3

section Ring
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)

private def subringDef_32 : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    rw [map_mul]
    nlinarith [w.nonneg a, w.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hw a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [AbsoluteValue.map_neg] using ha

private def polySubringDef : Subring F[X] := (mapRingHom (subringDef_32 w hw).subtype).range

private lemma coeff_iff_of_poly_lem_4 {p : F[X]} : p ∈ polySubringDef w hw ↔ ∀ n, w (p.coeff n) ≤ 1 := by
  rw [polySubringDef, mem_map_range, Subring.range_subtype]
  rfl

private lemma mem_of_poly_lem_7 {p : F[X]} (hp : p ∈ polySubringDef w hw) : derivative p ∈ polySubringDef w hw := by
  rw [coeff_iff_of_poly_lem_4] at *
  intro n
  rw [coeff_derivative]
  exact (subringDef_32 w hw).mul_mem (hp _)
    ((subringDef_32 w hw).add_mem (natCast_mem (subringDef_32 w hw) n) (subringDef_32 w hw).one_mem)

private lemma aux_mem_lem_841 {a : F} (ha : w a ≤ 1) : C a ∈ polySubringDef w hw := by
  rw [coeff_iff_of_poly_lem_4]
  intro n
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

private lemma aux_lem_80 {p : F[X]} (hp : p ∈ polySubringDef w hw) {c : F} (hc : w c ≤ 1) :
    w (p.eval c) ≤ 1 := by
  obtain ⟨p', rfl⟩ := hp
  have e : (mapRingHom (subringDef_32 w hw).subtype p').eval c =
      (subringDef_32 w hw).subtype (p'.eval ⟨c, hc⟩) := by
    rw [coe_mapRingHom, eval_map, ← eval₂_hom]
    rfl
  rw [e]
  exact (p'.eval ⟨c, hc⟩).2

private lemma matrix_det_mem_of_poly_lem {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X])
    (hM : ∀ i j, M i j ∈ polySubringDef w hw) :
    M.det ∈ polySubringDef w hw ∧ ∀ i j, M.adjugate i j ∈ polySubringDef w hw := by
  choose M' hM' using hM
  have e : M = (mapRingHom (subringDef_32 w hw).subtype).mapMatrix (Matrix.of M') := by
    ext i j : 1
    exact (hM' i j).symm
  refine ⟨⟨(Matrix.of M').det, ?_⟩, fun i j => ⟨(Matrix.of M').adjugate i j, ?_⟩⟩
  · rw [RingHom.map_det, ← e]
  · rw [e, ← RingHom.map_adjugate]
    rfl

variable (m : ℕ) (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X])

private lemma aux_mem_lem_1830 (hT : ∀ l l' a, T l l' a ∈ polySubringDef w hw)
    (hm : w ((m + 1 : F))⁻¹ ≤ 1) (l : Fin (m + 1)) (k : ℕ) (a : Fin (m + 1)) :
    aux_sym_8512 m T l k a ∈ polySubringDef w hw := by
  have hC := aux_mem_lem_841 w hw hm
  obtain ⟨aux_sym_6395, hadj⟩ := matrix_det_mem_of_poly_lem w hw (polyMatrixDef_8 m T) fun i j => hT i j 0
  have h_step_35907 : ∀ l a, polyMatrixDef_3 m T l a ∈ polySubringDef w hw := fun l a => by
    simp only [polyMatrixDef_3, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact (polySubringDef w hw).mul_mem hC (hadj _ _)
  have hderiv : ∀ l a, polyMatrixSumDef m T l a ∈ polySubringDef w hw := fun l a => by
    simp only [polyMatrixSumDef, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
    refine (polySubringDef w hw).mul_mem hC (Subring.sum_mem _ fun j _ => (polySubringDef w hw).mul_mem
      (Subring.sum_mem _ fun b _ => Subring.sum_mem _ fun c _ =>
        (polySubringDef w hw).mul_mem (mem_of_poly_lem_7 w hw (hT _ _ _)) (hT _ _ _)) (hadj _ _))
  induction k generalizing a with
  | zero => exact h_step_35907 l a
  | succ k ih =>
    simp only [aux_sym_8512]
    refine (polySubringDef w hw).add_mem ((polySubringDef w hw).sub_mem
      ((polySubringDef w hw).mul_mem (mem_of_poly_lem_7 w hw (ih a)) aux_sym_6395)
      ((polySubringDef w hw).mul_mem ((polySubringDef w hw).mul_mem (natCast_mem (polySubringDef w hw) _) (ih a))
        (mem_of_poly_lem_7 w hw aux_sym_6395)))
      (Subring.sum_mem _ fun b _ => (polySubringDef w hw).mul_mem (ih b) (hderiv b a))

end Ring


section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem alg_hom_eq_lem_272 (hV : AuxNs1781) (O : aux_decl_252 F K) :
    (∀ x ∈ O.1, ∀ y ∈ O.1, aux_sym_42 O (x + y) = aux_sym_42 O x + aux_sym_42 O y) ∧
    (∀ x ∈ O.1, ∀ y ∈ O.1, aux_sym_42 O (x * y) = aux_sym_42 O x * aux_sym_42 O y) ∧
    ∀ c : F, aux_sym_42 O (algebraMap F K c) = c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, hc⟩
  · rw [← hφ ⟨x + y, add_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_add]
    rfl
  · rw [← hφ ⟨x * y, mul_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_mul]
    rfl

variable (w : AbsoluteValue F ℝ) (𝓑 : AuxNs143 F K) (O : aux_decl_252 F K)

private def AuxNs4872 (f : K) : Prop := ∀ n : ℕ, 𝓑.D^[n] f ∈ O.1 ∧ w (aux_sym_42 O (𝓑.D^[n] f)) ≤ 1

variable {w 𝓑 O}

omit [NumberField F] in
private lemma AuxNs4872.aux_decl_81 {f : K} (hf : AuxNs4872 w 𝓑 O f) : AuxNs4872 w 𝓑 O (𝓑.D f) := fun n => by
  rw [← Function.iterate_succ_apply]
  exact hf (n + 1)

omit [NumberField F] in
private lemma AuxNs4872.aux_lem_21151 {f : K} (hf : f ∈ O.1) (aux_sym_6589 : w (aux_sym_42 O f) ≤ 1)
    (hd : AuxNs4872 w 𝓑 O (𝓑.D f)) : AuxNs4872 w 𝓑 O f
  | 0 => ⟨hf, aux_sym_6589⟩
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact hd n

private lemma AuxNs4872.const (hV : AuxNs1781) {c : F} (hc : w c ≤ 1) :
    AuxNs4872 w 𝓑 O (algebraMap F K c) := by
  refine AuxNs4872.aux_lem_21151 (O.2.1 c) (by rwa [(alg_hom_eq_lem_272 hV O).2.2]) fun n => ?_
  rw [Derivation.map_algebraMap, iterate_map_zero]
  refine ⟨O.1.zero_mem, ?_⟩
  rw [← (algebraMap F K).map_zero, (alg_hom_eq_lem_272 hV O).2.2, map_zero]
  exact zero_le_one

private lemma AuxNs4872.add (hV : AuxNs1781) (hw : IsNonarchimedean w) {f g : K}
    (hf : AuxNs4872 w 𝓑 O f) (hg : AuxNs4872 w 𝓑 O g) : AuxNs4872 w 𝓑 O (f + g) := fun n => by
  rw [iterate_map_add]
  refine ⟨add_mem (hf n).1 (hg n).1, ?_⟩
  rw [(alg_hom_eq_lem_272 hV O).1 _ (hf n).1 _ (hg n).1]
  exact (hw _ _).trans (max_le (hf n).2 (hg n).2)

private lemma AuxNs4872.mul (hV : AuxNs1781) (hw : IsNonarchimedean w) {f g : K}
    (hf : AuxNs4872 w 𝓑 O f) (hg : AuxNs4872 w 𝓑 O g) : AuxNs4872 w 𝓑 O (f * g) := by
  intro n
  induction n generalizing f g with
  | zero =>
    have aux_sym_706 : f ∈ O.1 ∧ w (aux_sym_42 O f) ≤ 1 := hf 0
    have hg0 : g ∈ O.1 ∧ w (aux_sym_42 O g) ≤ 1 := hg 0
    refine ⟨mul_mem aux_sym_706.1 hg0.1, ?_⟩
    change w (aux_sym_42 O (f * g)) ≤ 1
    rw [(alg_hom_eq_lem_272 hV O).2.1 _ aux_sym_706.1 _ hg0.1, map_mul]
    nlinarith [aux_sym_706.2, hg0.2, w.nonneg (aux_sym_42 O f), w.nonneg (aux_sym_42 O g)]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 := ih hf hg.aux_decl_81
    have h2 := ih hg hf.aux_decl_81
    rw [iterate_map_add]
    refine ⟨add_mem h1.1 h2.1, ?_⟩
    rw [(alg_hom_eq_lem_272 hV O).1 _ h1.1 _ h2.1]
    exact (hw _ _).trans (max_le h1.2 h2.2)

private lemma AuxNs4872.pow (hV : AuxNs1781) (hw : IsNonarchimedean w) {f : K}
    (hf : AuxNs4872 w 𝓑 O f) (k : ℕ) : AuxNs4872 w 𝓑 O (f ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, ← (algebraMap F K).map_one]
    exact AuxNs4872.const hV (by simp)
  | succ k ih => rw [pow_succ]; exact ih.mul hV hw hf

end Values

section Dual
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem aeval_eq_lem_55 (hV : AuxNs1781) (O : aux_decl_252 F K) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ aux_sym_42 O (aeval t p) = p.eval (aux_sym_42 O t) := by
  obtain ⟨aux_sym_1264, hmul, hc⟩ := alg_hom_eq_lem_272 hV O
  have aux_sym_5406 : ∀ n : ℕ, t ^ n ∈ O.1 ∧ aux_sym_42 O (t ^ n) = aux_sym_42 O t ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact O.1.one_mem, by simpa using hc 1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact mul_mem ih.1 ht, ?_⟩
      rw [pow_succ, hmul _ ih.1 _ ht, ih.2, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    rw [map_add, aux_sym_1264 _ hp.1 _ hq.1, hp.2, hq.2, eval_add]
  | monomial n a =>
    have ha : algebraMap F K a ∈ O.1 := O.2.1 a
    rw [aeval_monomial, eval_monomial]
    exact ⟨mul_mem ha (aux_sym_5406 n).1, by rw [hmul _ ha _ (aux_sym_5406 n).1, hc, (aux_sym_5406 n).2]⟩

private theorem sum_lem_261 (hV : AuxNs1781) (O : aux_decl_252 F K) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ aux_sym_42 O (∑ i ∈ s, f i) = ∑ i ∈ s, aux_sym_42 O (f i) := by
  classical
  obtain ⟨aux_sym_1264, -, hc⟩ := alg_hom_eq_lem_272 hV O
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact O.1.zero_mem, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [aux_sym_1264 _ (hf a) _ ih.1, ih.2]⟩

private theorem eval_sum_lem (hV : AuxNs1781) (𝓑 : AuxNs143 F K) (O : aux_decl_252 F K)
    (hD : ∀ f ∈ O.1, 𝓑.D f ∈ O.1) (ht : 𝓑.t ∈ O.1) (hω : ∀ a, 𝓑.ω a ∈ O.1)
    (h_step_35907 : ∀ a, 𝓑.dual a ∈ O.1)
    (hΔ : (polyDetDef_2 𝓑.m 𝓑.table).eval (aux_sym_42 O 𝓑.t) ≠ 0) (l : Fin (𝓑.m + 1)) (k : ℕ) :
    aux_sym_42 O (𝓑.D^[k] (𝓑.dual l)) =
      (∑ a, (aux_sym_8512 𝓑.m 𝓑.table l k a).eval (aux_sym_42 O 𝓑.t) * aux_sym_42 O (𝓑.ω a)) /
        (polyDetDef_2 𝓑.m 𝓑.table).eval (aux_sym_42 O 𝓑.t) ^ (k + 1) := by
  obtain ⟨-, hmul, -⟩ := alg_hom_eq_lem_272 hV O
  have h_step_25556 : ∀ j, 𝓑.D^[j] (𝓑.dual l) ∈ O.1 := by
    intro j
    induction j with
    | zero => exact h_step_35907 l
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  have h_step_39298 : ∀ n : ℕ, aeval 𝓑.t (polyDetDef_2 𝓑.m 𝓑.table) ^ n ∈ O.1 ∧
      aux_sym_42 O (aeval 𝓑.t (polyDetDef_2 𝓑.m 𝓑.table) ^ n) =
        (polyDetDef_2 𝓑.m 𝓑.table).eval (aux_sym_42 O 𝓑.t) ^ n := by
    intro n
    rw [← map_pow]
    obtain ⟨h1, h2⟩ := aeval_eq_lem_55 hV O ht (polyDetDef_2 𝓑.m 𝓑.table ^ n)
    exact ⟨h1, by rw [h2, eval_pow]⟩
  have h_step_12338 : ∀ a, aeval 𝓑.t (aux_sym_8512 𝓑.m 𝓑.table l k a) * 𝓑.ω a ∈ O.1 := fun a =>
    mul_mem (aeval_eq_lem_55 hV O ht _).1 (hω a)
  have h := congrArg (aux_sym_42 O) (aeval_sum_lem_7 𝓑 l k)
  rw [hmul _ (h_step_39298 (k + 1)).1 _ (h_step_25556 k), (h_step_39298 (k + 1)).2,
    (sum_lem_261 hV O Finset.univ _ h_step_12338).2] at h
  rw [eq_div_iff (pow_ne_zero _ hΔ), mul_comm, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmul _ (aeval_eq_lem_55 hV O ht _).1 _ (hω a), (aeval_eq_lem_55 hV O ht _).2]

theorem le_of_coeff_eval_lem (hV : AuxNs1781) (𝓑 : AuxNs143 F K) (y : K) (H : ℝ) (O : aux_decl_252 F K)
    (hP : AuxNs5089 𝓑 y H O) (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    (hT : ∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ 1) (hm : w ((𝓑.m + 1 : F))⁻¹ ≤ 1)
    (h_step_50472 : w (aux_sym_42 O 𝓑.t) ≤ 1) (h_step_34478 : ∀ a, w (aux_sym_42 O (𝓑.ω a)) ≤ 1)
    (h_step_4790 : w ((polyDetDef_2 𝓑.m 𝓑.table).eval (aux_sym_42 O 𝓑.t))⁻¹ ≤ 1) (b : 𝓑.AuxNs73) (n : ℕ) :
    𝓑.D^[n] (𝓑.s b) ∈ O.1 ∧ w (aux_sym_42 O (𝓑.D^[n] (𝓑.s b))) ≤ 1 := by
  obtain ⟨aux_sym_9857, hdisc, h_step_27226⟩ := hP
  have h_step_38711 : 𝓑.t ∈ O.1 := (h_step_27226 𝓑.t (Or.inl rfl)).1
  have hω : ∀ a, 𝓑.ω a ∈ O.1 := fun a => (h_step_27226 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))).1
  have h_step_35907 : ∀ a, 𝓑.dual a ∈ O.1 := fun a =>
    (h_step_27226 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))).1
  have hΔ : (polyDetDef_2 𝓑.m 𝓑.table).eval (aux_sym_42 O 𝓑.t) ≠ 0 := hdisc
  have aux_sym_8159 : ∀ l k a, aux_sym_8512 𝓑.m 𝓑.table l k a ∈ polySubringDef w hw := fun l k a =>
    aux_mem_lem_1830 w hw 𝓑.m 𝓑.table (fun l l' a => (coeff_iff_of_poly_lem_4 w hw).2 (hT l l' a)) hm l k a
  have h_step_20320 : ∀ l, AuxNs4872 w 𝓑 O (𝓑.dual l) := by
    intro l k
    have hk : 𝓑.D^[k] (𝓑.dual l) ∈ O.1 := by
      induction k with
      | zero => exact h_step_35907 l
      | succ j ih => rw [Function.iterate_succ_apply']; exact aux_sym_9857 _ ih
    refine ⟨hk, ?_⟩
    rw [eval_sum_lem hV 𝓑 O aux_sym_9857 h_step_38711 hω h_step_35907 hΔ l k, div_eq_mul_inv, map_mul, ← inv_pow,
      map_pow]
    have hnum : w (∑ a, (aux_sym_8512 𝓑.m 𝓑.table l k a).eval (aux_sym_42 O 𝓑.t) *
        aux_sym_42 O (𝓑.ω a)) ≤ 1 :=
      (subringDef_32 w hw).sum_mem fun a _ => (subringDef_32 w hw).mul_mem (aux_lem_80 w hw (aux_sym_8159 l k a) h_step_50472)
        (h_step_34478 a)
    have aux_sym_5406 : w ((polyDetDef_2 𝓑.m 𝓑.table).eval (aux_sym_42 O 𝓑.t))⁻¹ ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (w.nonneg _) h_step_4790
    have h0 := pow_nonneg (w.nonneg ((polyDetDef_2 𝓑.m 𝓑.table).eval (aux_sym_42 O 𝓑.t))⁻¹) (k + 1)
    nlinarith [w.nonneg (∑ a, (aux_sym_8512 𝓑.m 𝓑.table l k a).eval (aux_sym_42 O 𝓑.t) *
        aux_sym_42 O (𝓑.ω a))]
  have h_step_31840 : AuxNs4872 w 𝓑 O 𝓑.t := by
    refine AuxNs4872.aux_lem_21151 h_step_38711 h_step_50472 ?_
    rw [𝓑.fld_969, ← (algebraMap F K).map_one]
    exact AuxNs4872.const hV (by simp)
  exact ((h_step_31840.pow hV hw _).mul hV hw (h_step_20320 b.1)) n

end Dual

end NumberFieldDerivationNs3

end AuxNs3019.AuxNs6255
