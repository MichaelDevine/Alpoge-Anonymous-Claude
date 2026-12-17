module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureGaloisNumberFieldLe131
public import Proofs.Measure.MeasureGaloisNumberFieldLt7
public import Proofs.Measure.MeasureGaloisNumberFieldEq81

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs5183.smul {w : AuxNs1686 L} {ω : AuxNs26} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : AuxNs5183 w ω y x e δ) {c : ℝ≥0} (hc : 1 ≤ c) :
    AuxNs5183 w ω (c • y) (fun P => c • x P) (c * e) (c * δ) := by
  obtain ⟨g, hg0, aux_sym_1561, hm⟩ := h
  have hm' := hm
  unfold AuxNs26.AuxNs6603 at hm'
  have hδ : 0 ≤ δ := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hm'
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨fun P => c * g P, fun P => mul_nonneg hc0 (hg0 P), ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (c * g P) = c * ∑ P ∈ ω.S, ω.w P * g P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left aux_sym_1561 hc0
  · refine AuxNs26.AuxNs6603.mono ω hm (by nlinarith) fun P _ hP => ?_
    show dist (w.aux_sym_27 P (c • y)) (c • x P) ≤ c * g P + c * δ
    rw [w.aux_sym_925 P c y, aux_sym_10020.dist_eq_of_nnreal_lem]
    have := mul_le_mul_of_nonneg_left hP hc0
    linarith

theorem AuxNs5183.of_nnreal_lem_314 {w : AuxNs1686 L} {ω : AuxNs26} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : AuxNs5183 w ω y x e δ) (hδ : 0 ≤ δ) {c : ℝ≥0} (hc : c ≤ 1) :
    AuxNs5183 w ω (c • y) (fun P => c • x P) (c * e) δ := by
  obtain ⟨g, hg0, aux_sym_1561, hm⟩ := h
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨fun P => c * g P, fun P => mul_nonneg hc0 (hg0 P), ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (c * g P) = c * ∑ P ∈ ω.S, ω.w P * g P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left aux_sym_1561 hc0
  · refine AuxNs26.AuxNs6603.mono ω hm le_rfl fun P _ hP => ?_
    show dist (w.aux_sym_27 P (c • y)) (c • x P) ≤ c * g P + δ
    rw [w.aux_sym_925 P c y, aux_sym_10020.dist_eq_of_nnreal_lem]
    have h1 := mul_le_mul_of_nonneg_left hP hc0
    have h2 : (c : ℝ) * δ ≤ δ := mul_le_of_le_one_left hδ hc1
    linarith

theorem AuxNs5183.move {w : AuxNs1686 L} {ω : AuxNs26} {y : w.W.M.F} {x x' : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ η : ℝ} (h : AuxNs5183 w ω y x e δ) (hη : 0 ≤ η) (hx : ∀ P ∈ ω.S, dist (x P) (x' P) ≤ η) :
    AuxNs5183 w ω y x' (e + η) δ := by
  obtain ⟨g, hg0, aux_sym_1561, hm⟩ := h
  refine ⟨fun P => g P + η, fun P => add_nonneg (hg0 P) hη, ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (g P + η) = ∑ P ∈ ω.S, ω.w P * g P + η := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.aux_sym_7409, one_mul]
    rw [e1]
    linarith
  · refine AuxNs26.AuxNs6603.mono ω hm le_rfl fun P hP hd => ?_
    show dist (w.aux_sym_27 P y) (x' P) ≤ g P + η + δ
    have h1 := dist_triangle (w.aux_sym_27 P y) (x P) (x' P)
    have h2 := hx P hP
    have h3 : dist (w.aux_sym_27 P y) (x P) ≤ g P + δ := hd
    linarith

theorem AuxNs5183.aux_sym_314 {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : AuxNs5183 w ω y x e δ) (aux_sym_8534 : aux_sym_788) (h_step_23733 : aux_sym_2804 (aux_sym_8534.top w.W) ^ 2 ≤ S ^ 2) {ϱ : ℝ≥0}
    (h_step_2350 : (ϱ : ℝ) ≤ S) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + S ^ 4) (B + S ^ 30) ∧
      AuxNs5183 w ω y' (fun P => aux_sym_10207.AuxNs214.aux_sym_314 (w.A.res P) aux_sym_8534 ϱ (x P)) e (δ + S⁻¹ ^ 12) := by
  exact exists_of_nnreal_lem_3 hreg hy hR hB h aux_sym_8534 h_step_23733 h_step_2350

theorem AuxNs5183.exists_of_nnreal_list_lem {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 6) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : AuxNs5183 w ω y x e δ) (l : List (aux_sym_788 × ℝ≥0)) (hl : (l.length : ℝ) ≤ S)
    (h_step_23733 : ∀ b ∈ l, aux_sym_2804 (b.1.top w.W) ^ 2 ≤ S ^ 2 ∧ (b.2 : ℝ) ≤ S)
    (h_step_12468 : B + l.length * S ^ 30 ≤ G) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + l.length * S ^ 4) (B + l.length * S ^ 30) ∧
      AuxNs5183 w ω y' (fun P => l.foldr (fun b z => aux_sym_10207.AuxNs214.aux_sym_314 (w.A.res P) b.1 b.2 z) (x P)) e
        (δ + l.length * S⁻¹ ^ 12) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  induction l with
  | nil =>
    refine ⟨y, ?_, ?_⟩
    · simpa using hy
    · simpa using h
  | cons b l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl h_step_12468 ⊢
    have h_step_17229 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have h_step_52864 : (0 : ℝ) ≤ S ^ 30 := by positivity
    have e0 : ((l.length : ℝ) + 1) * S ^ 30 = l.length * S ^ 30 + S ^ 30 := by ring
    obtain ⟨aux_sym_2778, hy1, hc1⟩ := ih (by linarith) (fun c hc => h_step_23733 c (List.mem_cons_of_mem b hc)) (by linarith)
    have hR1 : R + l.length * S ^ 4 ≤ S ^ 7 := by
      have h5 := mul_le_mul_of_nonneg_right (by linarith : (l.length : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 4)
      have aux_sym_6595 : S * S ^ 4 = S ^ 5 := by ring
      have h_step_1224 : S ^ 5 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
      have h_step_40069 := mul_le_mul_of_nonneg_right (by linarith [hreg.1.1] : (2 : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 6)
      have h_step_33036 : S * S ^ 6 = S ^ 7 := by ring
      linarith
    obtain ⟨y2, hy2, aux_sym_514⟩ := exists_of_nnreal_lem_3 hreg hy1 hR1 (by linarith) hc1 b.1 (h_step_23733 b List.mem_cons_self).1
      (h_step_23733 b List.mem_cons_self).2
    refine ⟨y2, hy2.mono (le_of_eq (by ring)) (le_of_eq (by ring)), ?_⟩
    have aux_sym_7858 : δ + ((l.length : ℝ) + 1) * S⁻¹ ^ 12 = δ + l.length * S⁻¹ ^ 12 + S⁻¹ ^ 12 := by ring
    rw [aux_sym_7858]
    exact aux_sym_514

theorem zmod_mem_of_nnreal_lem_2 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → 𝓞 L} {B e : ℝ} (h : w.AuxNs3528 ω S n a V B e) :
    ∃ y : w.W.M.F, w.IsRat y (S ^ 3) B ∧
      ∀ E : (P : Nat.Primes) → σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), (∀ P ∈ ω.S, w.AuxNs1163 P n (aux_sym_358 S) (E P) V) →
        AuxNs5183 w ω y (fun P => w.aux_sym_345.aux_decl_413 P n (a P) (E P)) e 0 := by
  obtain ⟨y, f, hy, aux_sym_706, hfe, hd⟩ := h
  refine ⟨y, hy, fun E hE => ⟨f, aux_sym_706, hfe, AuxNs26.aux_lem_2689 ω fun P hP => ?_⟩⟩
  show dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (a P) (E P)) ≤ f P + 0
  rw [add_zero]
  exact hd P hP (E P) (hE P hP)

private theorem aux_eq_lem_14843 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (y : w.A.M.F) :
    w.aux_sym_27 P (Ext.MeasureGaloisNs91.auxDef_3681 w.toExt y) = w.A.auxDef_6224 P y := by
  rw [w.aux_sym_4429 hP]
  apply aux_sym_6440.ext
  funext a
  simp only [AuxStruct6.auxDef_6224, aux_sym_5890.auxDef_6224, aux_sym_6440.aux_sym_824, Ext.MeasureGaloisNs91.auxDef_3681, aux_sym_279.aux_sym_4084]
  rw [w.aux_sym_5909, w.fld_80 (w.auxDef_7721 P hP).1.P (w.auxDef_7721 P hP).2 (w.auxDef_7721 P hP).1.ι]
  rfl

theorem zmod_mem_of_nnreal_lem {w : AuxNs1686 L} {ω : AuxNs26} (hω : w.AuxStruct101 ω) {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → ℤ} {B e : ℝ}
    (h : w.aux_sym_345.AuxNs3528 ω S n a V B e) :
    ∃ y : w.W.M.F, w.IsRat y (S ^ 3) B ∧
      ∀ E : (P : Nat.Primes) → σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), (∀ P ∈ ω.S, aux_sym_9833.AuxNs1163 (aux_sym_358 S) (E P) V) →
        AuxNs5183 w ω y (fun P => w.aux_sym_345.aux_decl_413 P n (a P) (E P)) e 0 := by
  obtain ⟨y, f, hy, aux_sym_706, hfe, hd⟩ := h
  refine ⟨Ext.MeasureGaloisNs91.auxDef_3681 w.toExt y, ⟨Ext.MeasureGaloisNs91.aux_lem_5871 w.toExt hy.fin, ?_, ?_, ?_⟩,
    fun E hE => ⟨f, aux_sym_706, hfe, AuxNs26.aux_lem_2689 ω fun P hP => ?_⟩⟩
  · rw [← hy.mean]
    exact aux_sym_6440.aux_eq_lem_4859 (w.ext Unit) (fun U => Ext.MeasureGaloisNs91.aux_lem_19961 w.toExt U)
      (Ext.MeasureGaloisNs91.aux_eq_lem_270 w.toExt) y
  · exact (aux_sym_1256.aux_lem_23010 (w.ext Unit) (fun U => Ext.MeasureGaloisNs91.aux_lem_19961 w.toExt U)
      (Ext.MeasureGaloisNs91.aux_eq_lem_270 w.toExt) (δ := 0)).1 hy.range
  · rw [Ext.MeasureGaloisNs91.aux_eq_lem_4863 w.toExt hy.fin]
    exact hy.ht
  · show dist (w.aux_sym_27 P (Ext.MeasureGaloisNs91.auxDef_3681 w.toExt y)) (w.aux_sym_345.aux_decl_413 P n (a P) (E P)) ≤ f P + 0
    rw [add_zero]
    convert hd P hP (E P) (hE P hP) using 2
    congr 1
    exact aux_eq_lem_14843 w (hω hP) y

end aux_sym_10207.AuxNs214
