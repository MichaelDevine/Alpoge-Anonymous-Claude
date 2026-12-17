import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly23

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786

namespace MvpolyPolyNs63

open MvPolynomial AuxNs6402 Filter Topology

noncomputable section

variable {ι : Type}

structure AuxStruct114 (V : ℕ → Submodule ℝ (aux_sym_6047 ι)) : Prop where
  one : ∀ d, (1 : aux_sym_6047 ι) ∈ V d
  mono : ∀ {d e : ℕ}, d ≤ e → V d ≤ V e
  mul : ∀ {d e : ℕ} {f g : aux_sym_6047 ι}, f ∈ V d → g ∈ V e → f * g ∈ V (d + e)

variable {V : ℕ → Submodule ℝ (aux_sym_6047 ι)}

theorem AuxStruct114.const (hV : AuxStruct114 V) (d : ℕ) (c : ℝ) : (fun _ : ι → ℝ => c) ∈ V d := by
  convert (V d).smul_mem c (hV.one d) using 1
  funext x; simp

def aux_sym_4261 (V : ℕ → Submodule ℝ (aux_sym_6047 ι)) (d : ℕ) (F : (ι → ℝ) → ℂ) : Prop :=
  (fun x => (F x).re) ∈ V d ∧ (fun x => (F x).im) ∈ V d

theorem aux_sym_4261.const (hV : AuxStruct114 V) (d : ℕ) (c : ℂ) : aux_sym_4261 V d (fun _ => c) := ⟨hV.const d c.re, hV.const d c.im⟩

theorem aux_sym_4261.mono (hV : AuxStruct114 V) {d e : ℕ} (h : d ≤ e) {F : (ι → ℝ) → ℂ} (hF : aux_sym_4261 V d F) : aux_sym_4261 V e F :=
  ⟨hV.mono h hF.1, hV.mono h hF.2⟩

theorem aux_sym_4261.complex_lem_4 (hV : AuxStruct114 V) {d : ℕ} {f : aux_sym_6047 ι} (hf : f ∈ V d) : aux_sym_4261 V d (fun x => (f x : ℂ)) := by
  refine ⟨?_, ?_⟩
  · exact hf
  · exact hV.const d 0

theorem aux_sym_4261.add {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : aux_sym_4261 V d F) (hG : aux_sym_4261 V d G) :
    aux_sym_4261 V d (fun x => F x + G x) :=
  ⟨by convert (V d).add_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).add_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem aux_sym_4261.aux_sym_60 {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : aux_sym_4261 V d F) (hG : aux_sym_4261 V d G) :
    aux_sym_4261 V d (fun x => F x - G x) :=
  ⟨by convert (V d).sub_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).sub_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem aux_sym_4261.mul (hV : AuxStruct114 V) {d e : ℕ} {F G : (ι → ℝ) → ℂ} (hF : aux_sym_4261 V d F) (hG : aux_sym_4261 V e G) :
    aux_sym_4261 V (d + e) (fun x => F x * G x) :=
  ⟨by convert (V (d + e)).sub_mem (hV.mul hF.1 hG.1) (hV.mul hF.2 hG.2) using 1 <;> funext x <;> simp,
   by convert (V (d + e)).add_mem (hV.mul hF.1 hG.2) (hV.mul hF.2 hG.1) using 1 <;> funext x <;> simp⟩

theorem aux_sym_4261.aux_sym_39 {α : Type} (s : Finset α) {d : ℕ} (F : α → (ι → ℝ) → ℂ) (h : ∀ a ∈ s, aux_sym_4261 V d (F a)) :
    aux_sym_4261 V d (fun x => ∑ a ∈ s, F a x) :=
  ⟨by convert (V d).sum_mem (fun a ha => (h a ha).1) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.re_sum],
   by convert (V d).sum_mem (fun a ha => (h a ha).2) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.im_sum]⟩

theorem aux_sym_4261.aux_decl_100 (hV : AuxStruct114 V) {α : Type} [DecidableEq α] (s : Finset α) (dg : α → ℕ) (F : α → (ι → ℝ) → ℂ)
    (h : ∀ a ∈ s, aux_sym_4261 V (dg a) (F a)) : aux_sym_4261 V (∑ a ∈ s, dg a) (fun x => ∏ a ∈ s, F a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_4261.const hV 0 1
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp only [Finset.prod_insert ha]
    exact aux_sym_4261.mul hV (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem aux_sym_4261.pow (hV : AuxStruct114 V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : aux_sym_4261 V d F) (m : ℕ) :
    aux_sym_4261 V (d * m) (fun x => F x ^ m) := by
  induction m with
  | zero => simpa using aux_sym_4261.const hV 0 1
  | succ m ih =>
    simp only [pow_succ]
    rw [Nat.mul_succ]
    exact aux_sym_4261.mul hV ih hF

theorem aux_sym_4261.aux_sym_1914 (hV : AuxStruct114 V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : aux_sym_4261 V d F) :
    (fun x => Complex.normSq (F x)) ∈ V (2 * d) := by
  rw [two_mul]
  convert (V (d + d)).add_mem (hV.mul hF.1 hF.1) (hV.mul hF.2 hF.2) using 1
  funext x; simp [Complex.normSq_apply]

theorem aux_sym_4261.eval (hV : AuxStruct114 V) {n : ℕ} (J : (ι → ℝ) → Fin n → ℂ) (aux_sym_5952 : ∀ k, aux_sym_4261 V 4 (fun x => J x k))
    (G : MvPolynomial (Fin n) ℂ) {δ : ℕ} (hG : G.totalDegree ≤ δ) :
    aux_sym_4261 V (4 * δ) (fun x => MvPolynomial.eval (J x) G) := by
  have e : (fun x => MvPolynomial.eval (J x) G) = fun x => ∑ m ∈ G.support, G.coeff m * ∏ i, J x i ^ m i := by
    funext x; exact MvPolynomial.eval_eq' (J x) G
  rw [e]
  refine aux_sym_4261.aux_sym_39 _ _ fun m hm => ?_
  have h1 : aux_sym_4261 V (0 + ∑ i, 4 * m i) (fun x => G.coeff m * ∏ i, J x i ^ m i) :=
    aux_sym_4261.mul hV (aux_sym_4261.const hV 0 _) (aux_sym_4261.aux_decl_100 hV Finset.univ (fun i => 4 * m i) (fun i x => J x i ^ m i)
      (fun i _ => aux_sym_4261.pow hV (aux_sym_5952 i) (m i)))
  refine aux_sym_4261.mono hV ?_ h1
  rw [zero_add, ← Finset.mul_sum]
  refine Nat.mul_le_mul_left 4 (le_trans ?_ hG)
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

def complexDef_629 {n : ℕ} (a : Fin n → Fin n) (z : Fin n → ℂ) (e : Fin n → Fin 2 → Fin 2 → ℝ) (i : Fin n) : ℂ :=
  (e i 0 0 : ℂ) * z (a i) + (e i 0 1 : ℂ) - z i * ((e i 1 0 : ℂ) * z (a i) + (e i 1 1 : ℂ))

def aux_sym_1876 {n : ℕ} (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ G ∈ aux_sym_4881, Complex.normSq (MvPolynomial.eval j G) + ∑ i, Complex.normSq (complexDef_629 a z e i)

theorem aux_lem_30542 (hV : AuxStruct114 V) {n δ : ℕ} (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (hG : ∀ G ∈ aux_sym_4881, G.totalDegree ≤ δ) (J Z : (ι → ℝ) → Fin n → ℂ) (E : (ι → ℝ) → Fin n → Fin 2 → Fin 2 → ℝ)
    (aux_sym_5952 : ∀ k, aux_sym_4261 V 4 (fun x => J x k)) (aux_sym_5944 : ∀ k, aux_sym_4261 V 1 (fun x => Z x k))
    (hE : ∀ i r s, (fun x => E x i r s) ∈ V 1) :
    (fun x => aux_sym_1876 aux_sym_4881 a (J x) (Z x) (E x)) ∈ V (8 * δ + 6) := by
  have h1 : ∀ G ∈ aux_sym_4881, (fun x => Complex.normSq (MvPolynomial.eval (J x) G)) ∈ V (8 * δ + 6) := fun G hG' =>
    hV.mono (by omega) (aux_sym_4261.aux_sym_1914 hV (aux_sym_4261.eval hV J aux_sym_5952 G (hG G hG')))
  have h2 : ∀ i, (fun x => Complex.normSq (complexDef_629 a (Z x) (E x) i)) ∈ V (8 * δ + 6) := fun i => by
    have c : ∀ r s, aux_sym_4261 V 1 (fun x => (E x i r s : ℂ)) := fun r s => aux_sym_4261.complex_lem_4 hV (hE i r s)
    have t1 : aux_sym_4261 V 3 (fun x => (E x i 0 0 : ℂ) * Z x (a i) + (E x i 0 1 : ℂ)) :=
      aux_sym_4261.mono hV (by norm_num) (aux_sym_4261.add (aux_sym_4261.mul hV (c 0 0) (aux_sym_5944 (a i))) (aux_sym_4261.mono hV (by norm_num) (c 0 1)))
    have t2 : aux_sym_4261 V 3 (fun x => Z x i * ((E x i 1 0 : ℂ) * Z x (a i) + (E x i 1 1 : ℂ))) :=
      aux_sym_4261.mul hV (aux_sym_5944 i) (aux_sym_4261.add (aux_sym_4261.mul hV (c 1 0) (aux_sym_5944 (a i))) (aux_sym_4261.mono hV (by norm_num) (c 1 1)))
    exact hV.mono (by omega) (aux_sym_4261.aux_sym_1914 hV (aux_sym_4261.aux_sym_60 t1 t2))
  have h3 := (V (8 * δ + 6)).add_mem ((V (8 * δ + 6)).sum_mem h1) ((V (8 * δ + 6)).sum_mem (t := Finset.univ) fun i _ => h2 i)
  convert h3 using 1
  funext x; simp [aux_sym_1876, Finset.sum_apply]


def aux_sym_7729 (ι : Type) (d : ℕ) : Submodule ℝ (aux_sym_6047 ι) where
  carrier := {f | ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x F = f x}
  add_mem' := by
    rintro f g ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F + G, (totalDegree_add F G).trans (max_le hF hG), fun x => by simp [hF', hG']⟩
  zero_mem' := ⟨0, by simp, fun x => by simp⟩
  smul_mem' := by
    rintro c f ⟨F, hF, hF'⟩
    refine ⟨C c * F, (totalDegree_mul _ _).trans (by simpa using hF), fun x => ?_⟩
    simp [hF']

theorem aux_sym_7729.aux_sym_8744 : AuxStruct114 (aux_sym_7729 ι) where
  one d := ⟨1, by simp, fun x => by simp⟩
  mono {d e} h := by
    rintro f ⟨F, hF, hF'⟩
    exact ⟨F, hF.trans h, hF'⟩
  mul {d e f g} := by
    rintro ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F * G, (totalDegree_mul F G).trans (add_le_add hF hG), fun x => by simp [hF', hG']⟩

theorem aux_sym_4821 [Fintype ι] [DecidableEq ι] (L : List (aux_sym_6047 ι)) (i : ι) : (fun x : ι → ℝ => x i) ∈ W L :=
  Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem W.aux_sym_8744 [Fintype ι] [DecidableEq ι] (al : auxDef_9491) (L : List (aux_sym_6047 ι)) : AuxStruct114 (fun d => W L ^ d) where
  one d := by
    have h1 : (1 : aux_sym_6047 ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))
    simpa using Submodule.pow_mem_pow (W L) h1 d
  mono {d e} h := (al.1 ι L 0 d).1 e h
  mul {d e f g} hf hg := by
    show f * g ∈ W L ^ (d + e)
    rw [pow_add]
    exact Submodule.mul_mem_mul hf hg

theorem aux_eq_lem_5002 : ∀ k x : ℕ, AuxNs1566.aux_sym_8248 k x = AuxNs6402.aux_sym_8248 k x
  | 0, x => rfl
  | k + 1, x => by simp only [AuxNs1566.aux_sym_8248, AuxNs6402.aux_sym_8248, aux_eq_lem_5002 k x]

abbrev aux_sym_6119 (n : ℕ) : Type := (Fin n × Fin 2 × Fin 2) ⊕ (Fin n × Fin 2)

def c₁ {n : ℕ} (i : Fin n) : aux_sym_6119 n := Sum.inr (i, 0)
def c₂ {n : ℕ} (i : Fin n) : aux_sym_6119 n := Sum.inr (i, 1)

def aux_sym_2064 (n : ℕ) : Finset (aux_sym_6119 n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

def aux_sym_5578 {n : ℕ} (x : aux_sym_6119 n → ℝ) : Fin n → ℂ := fun i => AuxNs1566.K.aux_sym_4636 c₁ c₂ x i

def aux_sym_8258 {n : ℕ} (x : aux_sym_6119 n → ℝ) : Fin n → Fin 2 → Fin 2 → ℝ := fun i r s => x (Sum.inl (i, r, s))

def aux_sym_10862 {n : ℕ} (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) : aux_sym_6047 (aux_sym_6119 n) :=
  fun x => aux_sym_1876 aux_sym_4881 a (aux_sym_2662.aux_sym_3524 (aux_sym_5578 x)) (aux_sym_5578 x) (aux_sym_8258 x)

def aux_sym_283 {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) : aux_sym_6119 n → ℝ :=
  Sum.elim (fun e => G e.1 e.2.1 e.2.2) (fun e => if e.2 = 0 then (w e.1).1 else (w e.1).2)

theorem aux_injective_lem_173 (n : ℕ) : Function.Injective (Sum.elim (c₁ (n := n)) c₂) := by
  rintro (i | i) (j | j) h <;> simp [c₁, c₂, Fin.ext_iff] at h ⊢ <;> exact h

theorem aux_lem_29019 {n : ℕ} (e : Fin n × Fin 2 × Fin 2) : (Sum.inl e : aux_sym_6119 n) ∈ aux_sym_2064 n := by simp [aux_sym_2064]

theorem aux_lem_4152 {n : ℕ} (e : Fin n × Fin 2) : (Sum.inr e : aux_sym_6119 n) ∉ aux_sym_2064 n := by simp [aux_sym_2064]

theorem card_lem_168 (n : ℕ) : (aux_sym_2064 n).card = 4 * n := by
  rw [aux_sym_2064, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  ring

theorem card_eq_lem_195 (n : ℕ) : Fintype.card (aux_sym_6119 n) = 6 * n := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

theorem aux_eq_lem_13253 {n : ℕ} {x y : aux_sym_6119 n → ℝ} (h : ∀ i, i ∉ aux_sym_2064 n → x i = y i) : aux_sym_5578 x = aux_sym_5578 y := by
  funext k
  simp only [aux_sym_5578, AuxNs1566.K.aux_sym_4636]
  rw [h (c₁ k) (aux_lem_4152 (k, 0)), h (c₂ k) (aux_lem_4152 (k, 1))]

theorem aux_eq_lem_5408 {n : ℕ} (x p : aux_sym_6119 n → ℝ) : aux_sym_5578 ((aux_sym_2064 n).piecewise x p) = aux_sym_5578 p :=
  aux_eq_lem_13253 fun i hi => Finset.piecewise_eq_of_notMem _ _ _ hi

theorem aux_eq_lem_16190 {n : ℕ} (x p : aux_sym_6119 n → ℝ) : aux_sym_8258 ((aux_sym_2064 n).piecewise x p) = aux_sym_8258 x := by
  funext i r s
  exact Finset.piecewise_eq_of_mem _ _ _ (aux_lem_29019 _)

theorem aux_eq_lem_2231 {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) :
    aux_sym_5578 (aux_sym_283 G w) = fun i => AuxNs1566.K.aux_sym_4812 (w i).1 (w i).2 := by
  funext i
  simp [aux_sym_5578, AuxNs1566.K.aux_sym_4636, aux_sym_283, c₁, c₂]

theorem aux_sym_1188 (h_step_51152 : AuxNs1566.K.aux_sym_3765) (t u : ℝ) : |(AuxNs1566.K.aux_sym_4812 t u).re| < 1 ∧ 3 / 4 < (AuxNs1566.K.aux_sym_4812 t u).im := by
  have h : AuxNs1566.K.aux_sym_4812 t u ∈ Set.range (fun p : ℝ × ℝ => AuxNs1566.K.aux_sym_4812 p.1 p.2) := ⟨(t, u), rfl⟩
  rw [h_step_51152.2.2.2] at h
  exact h

theorem eq_of_complex_lem_566 {w : ℂ} (hw : 0 < w.im) : aux_sym_2662.aux_sym_5590 w = aux_sym_1422.aux_sym_5590 w := by
  rw [aux_sym_2662.aux_sym_5590, dif_pos hw, aux_sym_1422.aux_sym_5590, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem aux_lem_26709 {z : ℂ} (h1 : |z.re| ≤ 1 / 2) (h2 : 1 ≤ ‖z‖) (h3 : 0 < z.im) : |z.re| < 1 ∧ 3 / 4 < z.im := by
  refine ⟨by linarith, ?_⟩
  have e : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h4 : 1 ≤ ‖z‖ ^ 2 := by nlinarith
  have h5 : z.re * z.re ≤ 1 / 4 := by
    have := abs_le.mp h1
    nlinarith [this.1, this.2]
  nlinarith

theorem aux_lem_30004 (h_step_51152 : AuxNs1566.K.aux_sym_3765) {n : ℕ} {x y : aux_sym_6119 n → ℝ} {i : aux_sym_6119 n} (hi : i ∉ aux_sym_2064 n) (h : x i ≠ y i) :
    aux_sym_5578 x ≠ aux_sym_5578 y := by
  intro he
  rcases i with e | ⟨k, b⟩
  · exact hi (aux_lem_29019 e)
  · have hk := congrFun he k
    simp only [aux_sym_5578, AuxNs1566.K.aux_sym_4636] at hk
    have := @h_step_51152.2.2.1 (x (c₁ k), x (c₂ k)) (y (c₁ k), y (c₂ k)) hk
    simp only [Prod.mk.injEq] at this
    fin_cases b
    · exact h this.1
    · exact h this.2

theorem mvpoly_eval_iff_of_complex_lem_2 {n : ℕ} (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) :
    aux_sym_1876 aux_sym_4881 a j z e = 0 ↔ (∀ G ∈ aux_sym_4881, MvPolynomial.eval j G = 0) ∧ ∀ i, complexDef_629 a z e i = 0 := by
  have hA : 0 ≤ ∑ G ∈ aux_sym_4881, Complex.normSq (MvPolynomial.eval j G) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hB : 0 ≤ ∑ i, Complex.normSq (complexDef_629 a z e i) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [aux_sym_1876, add_eq_zero_iff_of_nonneg hA hB, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  simp

theorem poly_complex_eq_lem_7 (aux_sym_4628 : Polynomial (Polynomial ℝ)) (t y : ℝ) :
    (aux_sym_4628.map (Polynomial.mapRingHom Complex.ofRealHom)).evalEval (t : ℂ) (y : ℂ) = ((aux_sym_4628.evalEval t y : ℝ) : ℂ) := by
  simp only [Polynomial.evalEval]
  have h1 : (Polynomial.C (y : ℂ)) = Polynomial.mapRingHom Complex.ofRealHom (Polynomial.C y) := by simp
  rw [h1, Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem poly_complex_lem_6 (aux_sym_4628 : Polynomial (Polynomial ℝ)) (t : ℝ) :
    (aux_sym_4628.map (Polynomial.mapRingHom Complex.ofRealHom)).map (Polynomial.evalRingHom (t : ℂ)) =
      (aux_sym_4628.map (Polynomial.evalRingHom t)).map Complex.ofRealHom := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem of_mvpoly_complex_lem_47 {n : ℕ} (h_step_51152 : AuxNs1566.K.aux_sym_3765) (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (aux_sym_1951 : Finset (Fin n)) (q : aux_sym_6119 n → ℝ)
    (aux_sym_6395 : ∀ i, 0 < aux_sym_8258 q i 0 0 * aux_sym_8258 q i 1 1 - aux_sym_8258 q i 0 1 * aux_sym_8258 q i 1 0)
    (aux_sym_10051 : ∀ i ∈ aux_sym_1951, aux_sym_8258 q i 1 0 ≠ 0) (hw : ¬ polyEventuallyNhdsDef (aux_sym_10862 aux_sym_4881 a) (aux_sym_2064 n) q) : mvpolyPolyMatrixDef_2 aux_sym_4881 a aux_sym_1951 (aux_sym_5578 q) := by
  simp only [polyEventuallyNhdsDef, not_forall, Filter.not_eventually] at hw
  obtain ⟨H, hH⟩ := hw
  have aux_sym_398 : ∀ᶠ x in 𝓝 q, ∀ i, 0 < aux_sym_8258 x i 0 0 * aux_sym_8258 x i 1 1 - aux_sym_8258 x i 0 1 * aux_sym_8258 x i 1 0 ∧
      (i ∈ aux_sym_1951 → aux_sym_8258 x i 1 0 ≠ 0) := by
    rw [Filter.eventually_all]
    intro i
    have hc1 : Continuous fun x : aux_sym_6119 n → ℝ => aux_sym_8258 x i 0 0 * aux_sym_8258 x i 1 1 - aux_sym_8258 x i 0 1 * aux_sym_8258 x i 1 0 := by
      simp only [aux_sym_8258]; fun_prop
    have aux_sym_514 : Continuous fun x : aux_sym_6119 n → ℝ => aux_sym_8258 x i 1 0 := by
      simp only [aux_sym_8258]; fun_prop
    refine (continuousAt_const.eventually_lt hc1.continuousAt (aux_sym_6395 i)).and ?_
    by_cases hi : i ∈ aux_sym_1951
    · exact (aux_sym_514.continuousAt.eventually_ne (aux_sym_10051 i hi)).mono fun x hx _ => hx
    · exact Filter.Eventually.of_forall fun x h => absurd h hi
  have hcont : Continuous (aux_sym_5578 : (aux_sym_6119 n → ℝ) → Fin n → ℂ) := by
    refine continuous_pi fun k => ?_
    have h1 := h_step_51152.2.1
    have h2 : Continuous fun x : aux_sym_6119 n → ℝ => (x (c₁ k), x (c₂ k)) := by fun_prop
    exact h1.comp h2
  have ht : Tendsto aux_sym_5578 (𝓝[{x | aux_sym_5578 x ≠ aux_sym_5578 q}] q) (𝓝[≠] aux_sym_5578 q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hcont.tendsto q).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun x hx => hx)
  refine ⟨fun i r s => (H (Sum.inl (i, r, s))).map (Polynomial.mapRingHom Complex.ofRealHom),
    ht.frequently (frequently_nhdsWithin_iff.mpr ((hH.and_eventually aux_sym_398).mono ?_))⟩
  rintro x ⟨⟨hg0, ⟨t, ht'⟩, i, hi, hxi⟩, hx⟩
  obtain ⟨h_step_41509, h_step_12408⟩ := (mvpoly_eval_iff_of_complex_lem_2 aux_sym_4881 a _ _ _).mp hg0
  refine ⟨⟨fun G hG => h_step_41509 G hG, fun i => Matrix.of fun r s => ((aux_sym_8258 x i r s : ℝ) : ℂ), (t : ℂ), fun k => ?_⟩,
    aux_lem_30004 h_step_51152 hi hxi⟩
  refine ⟨?_, ?_, ?_, fun r s => ?_⟩
  · have hd : (Matrix.of fun r s => ((aux_sym_8258 x k r s : ℝ) : ℂ)).det =
        ((aux_sym_8258 x k 0 0 * aux_sym_8258 x k 1 1 - aux_sym_8258 x k 0 1 * aux_sym_8258 x k 1 0 : ℝ) : ℂ) := by
      simp [Matrix.det_fin_two]
    rw [hd]
    exact_mod_cast (hx k).1.ne'
  · have := h_step_12408 k
    simp only [complexDef_629, sub_eq_zero] at this
    simpa [Matrix.of_apply] using this
  · intro hk
    simp only [Matrix.of_apply]
    exact_mod_cast (hx k).2 hk
  · obtain ⟨h1, h2⟩ := ht' (Sum.inl (k, r, s)) (aux_lem_29019 _)
    refine ⟨?_, ?_⟩
    · rw [poly_complex_lem_6]
      exact (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr h1
    · simp only [Matrix.of_apply, aux_sym_8258]
      rw [poly_complex_eq_lem_7, h2, Complex.ofReal_zero]

theorem aux_lem_23488 (al : AuxNs6402.auxDef_9491) (h_step_51152 : AuxNs1566.K.aux_sym_3765) (aux_sym_4323 : auxDef_8018) : aux_sym_1448 := by
  intro n₀ h hh n hn δ aux_sym_4881 a aux_sym_1951 T aux_sym_4990 h_step_22058 hT h_step_52683 hcard
  by_contra hno
  push_neg at hno
  obtain ⟨K, hK⟩ := h_step_51152.1
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = 8 * δ + h + 6 * n + 16 := ⟨_, rfl⟩
  have h_step_10886 : 16 ≤ S := by omega
  have h_step_28619 : Fintype.card (aux_sym_6119 n) ≤ S := by rw [card_eq_lem_195]; omega
  obtain ⟨L, h_step_6258, hL⟩ := hK (aux_sym_6119 n) (Fin n) c₁ c₂ S (aux_injective_lem_173 n) h_step_10886 h_step_28619
  have hg : ∀ z : Fin n → ℂ, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ, z ∈ aux_sym_4990 →
      ((∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ aux_sym_2662.mvpolyMatrixDetDef_2 aux_sym_4881 a aux_sym_1951 g z) := by
    intro z
    by_cases hz : z ∈ aux_sym_4990
    · obtain ⟨g, hg⟩ := h_step_52683 z hz
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' hz⟩
  choose aux_sym_7426 hgm using hg
  have hc : ∀ w : ℂ, ∃ aux_sym_8463 : ℝ × ℝ, |w.re| < 1 → 3 / 4 < w.im → AuxNs1566.K.aux_sym_4812 aux_sym_8463.1 aux_sym_8463.2 = w := by
    intro w
    by_cases hw : |w.re| < 1 ∧ 3 / 4 < w.im
    · have hr : w ∈ Set.range (fun p : ℝ × ℝ => AuxNs1566.K.aux_sym_4812 p.1 p.2) := by rw [h_step_51152.2.2.2]; exact hw
      obtain ⟨aux_sym_8463, htu⟩ := hr
      exact ⟨aux_sym_8463, fun _ _ => htu⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose aux_sym_7755 hcz using hc
  have h_step_45611 : ∀ z ∈ aux_sym_4990, aux_sym_5578 (aux_sym_283 (aux_sym_7426 z) fun i => aux_sym_7755 (z i)) = z := by
    intro z hz
    rw [aux_eq_lem_2231]
    funext i
    have hb := (hgm z hz).2.2 i
    have aux_sym_3409 := aux_lem_26709 hb.1 hb.2.1 hb.2.2.1
    exact hcz (z i) aux_sym_3409.1 aux_sym_3409.2
  set P : Finset (aux_sym_6119 n → ℝ) := aux_sym_4990.image fun z => aux_sym_283 (aux_sym_7426 z) fun i => aux_sym_7755 (z i) with h_step_45036
  have hinj : Set.InjOn (fun z => aux_sym_283 (aux_sym_7426 z) fun i => aux_sym_7755 (z i)) aux_sym_4990 := by
    intro z hz z' hz' he
    have := congrArg aux_sym_5578 he
    simp only at this
    rw [h_step_45611 z hz, h_step_45611 z' hz'] at this
    exact this
  have hP : P.card = aux_sym_4990.card := Finset.card_image_of_injOn hinj
  have h_step_11129 : aux_sym_10862 aux_sym_4881 a ∈ W L ^ S := by
    have hV := W.aux_sym_8744 al L
    have aux_sym_5952 : ∀ k, aux_sym_4261 (fun d => W L ^ d) 4 (fun x => aux_sym_2662.aux_sym_3524 (aux_sym_5578 x) k) := fun k => by
      have e : (fun x => aux_sym_2662.aux_sym_3524 (aux_sym_5578 x) k) = fun x => aux_sym_1422.aux_sym_5590 (AuxNs1566.K.aux_sym_4636 c₁ c₂ x k) :=
        funext fun x => eq_of_complex_lem_566 (w := aux_sym_5578 x k) (lt_trans (by norm_num : (0 : ℝ) < 3 / 4) (aux_sym_1188 h_step_51152 (x (c₁ k)) (x (c₂ k))).2)
      rw [e]
      exact ⟨(hL k).2.2.1, (hL k).2.2.2⟩
    have aux_sym_5944 : ∀ k, aux_sym_4261 (fun d => W L ^ d) 1 (fun x => aux_sym_5578 x k) := fun k =>
      ⟨by show (fun x => (aux_sym_5578 x k).re) ∈ W L ^ 1; rw [pow_one]; exact (hL k).1,
       by show (fun x => (aux_sym_5578 x k).im) ∈ W L ^ 1; rw [pow_one]; exact (hL k).2.1⟩
    have hE : ∀ i r s, (fun x => aux_sym_8258 x i r s) ∈ (fun d => W L ^ d) 1 := fun i r s => by
      show (fun x => aux_sym_8258 x i r s) ∈ W L ^ 1
      rw [pow_one]
      exact aux_sym_4821 L (Sum.inl (i, r, s))
    exact hV.mono (by omega) (aux_lem_30542 hV aux_sym_4881 a h_step_22058 (fun x => aux_sym_2662.aux_sym_3524 (aux_sym_5578 x)) aux_sym_5578 aux_sym_8258 aux_sym_5952 aux_sym_5944 hE)
  have aux_sym_8159 : ∀ p : aux_sym_6119 n → ℝ, ∃ F : MvPolynomial (aux_sym_6119 n) ℝ, F.totalDegree ≤ S ∧
      ∀ x, MvPolynomial.eval x F = aux_sym_10862 aux_sym_4881 a ((aux_sym_2064 n).piecewise x p) := by
    intro p
    have hV := aux_sym_7729.aux_sym_8744 (ι := aux_sym_6119 n)
    have aux_sym_5952 : ∀ k, aux_sym_4261 (aux_sym_7729 (aux_sym_6119 n)) 4 (fun x => aux_sym_2662.aux_sym_3524 (aux_sym_5578 ((aux_sym_2064 n).piecewise x p)) k) := fun k => by
      simp only [aux_eq_lem_5408]
      exact aux_sym_4261.const hV 4 _
    have aux_sym_5944 : ∀ k, aux_sym_4261 (aux_sym_7729 (aux_sym_6119 n)) 1 (fun x => aux_sym_5578 ((aux_sym_2064 n).piecewise x p) k) := fun k => by
      simp only [aux_eq_lem_5408]
      exact aux_sym_4261.const hV 1 _
    have hE : ∀ i r s, (fun x => aux_sym_8258 ((aux_sym_2064 n).piecewise x p) i r s) ∈ aux_sym_7729 (aux_sym_6119 n) 1 := fun i r s => by
      simp only [aux_eq_lem_16190]
      exact ⟨X (Sum.inl (i, r, s)), by simp, fun x => by simp [aux_sym_8258]⟩
    obtain ⟨F, hF, hF'⟩ := aux_lem_30542 hV aux_sym_4881 a h_step_22058 _ _ _ aux_sym_5952 aux_sym_5944 hE
    exact ⟨F, hF.trans (by omega), hF'⟩
  have h_step_9309 : AuxStruct249 K S L (aux_sym_10862 aux_sym_4881 a) (aux_sym_2064 n) T P := by
    refine ⟨h_step_6258, h_step_11129, hT, aux_sym_8159, ?_⟩
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have aux_sym_10234 := h_step_45611 z hz
    refine ⟨?_, ?_, ?_⟩
    · show aux_sym_1876 aux_sym_4881 a _ _ _ = 0
      rw [mvpoly_eval_iff_of_complex_lem_2, aux_sym_10234]
      refine ⟨(hgm z hz).2.1, fun i => ?_⟩
      have hr := (hgm z hz).2.2 i
      simp only [complexDef_629, aux_sym_8258, aux_sym_283, Sum.elim_inl, sub_eq_zero]
      exact hr.2.2.2.2.1
    · intro l hl
      rcases Finset.mem_map.mp hl with ⟨⟨i, r, s⟩, -, rfl⟩
      obtain ⟨⟨m, hm⟩, hle⟩ := (hgm z hz).1 i r s
      exact ⟨hle, m, hm⟩
    · intro p' hp'
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hp'
      refine ⟨fun _ => ?_, fun hoff => ?_⟩
      · by_contra hw
        refine hno z hz ?_
        have hd : ∀ i, 0 < aux_sym_8258 ((aux_sym_2064 n).piecewise (aux_sym_283 (aux_sym_7426 z') fun i => aux_sym_7755 (z' i)) (aux_sym_283 (aux_sym_7426 z) fun i => aux_sym_7755 (z i))) i 0 0 *
            aux_sym_8258 ((aux_sym_2064 n).piecewise (aux_sym_283 (aux_sym_7426 z') fun i => aux_sym_7755 (z' i)) (aux_sym_283 (aux_sym_7426 z) fun i => aux_sym_7755 (z i))) i 1 1 -
            aux_sym_8258 ((aux_sym_2064 n).piecewise (aux_sym_283 (aux_sym_7426 z') fun i => aux_sym_7755 (z' i)) (aux_sym_283 (aux_sym_7426 z) fun i => aux_sym_7755 (z i))) i 0 1 *
            aux_sym_8258 ((aux_sym_2064 n).piecewise (aux_sym_283 (aux_sym_7426 z') fun i => aux_sym_7755 (z' i)) (aux_sym_283 (aux_sym_7426 z) fun i => aux_sym_7755 (z i))) i 1 0 := by
          intro i
          rw [aux_eq_lem_16190]
          have hr := (hgm z' hz').2.2 i
          have := hr.2.2.2.1
          rw [Matrix.det_fin_two] at this
          exact this
        have hc : ∀ i ∈ aux_sym_1951, aux_sym_8258 ((aux_sym_2064 n).piecewise (aux_sym_283 (aux_sym_7426 z') fun i => aux_sym_7755 (z' i)) (aux_sym_283 (aux_sym_7426 z) fun i => aux_sym_7755 (z i))) i 1 0 ≠ 0 := by
          intro i hi
          rw [aux_eq_lem_16190]
          exact ((hgm z' hz').2.2 i).2.2.2.2.2 hi |>.2
        have := of_mvpoly_complex_lem_47 h_step_51152 aux_sym_4881 a aux_sym_1951 _ hd hc hw
        rwa [aux_eq_lem_5408, aux_sym_10234] at this
      · have e : z = z' := aux_sym_10234.symm.trans ((aux_eq_lem_13253 hoff).trans (h_step_45611 z' hz'))
        subst e
        rfl
  have h_step_45713 := aux_sym_4323 8 K (aux_sym_6119 n) S L (aux_sym_10862 aux_sym_4881 a) (aux_sym_2064 n) T P h_step_9309
  rw [hP, card_lem_168] at h_step_45713
  have h_step_8953 : AuxNs6402.aux_sym_8248 (4 * n + 8 + 11) S ≤ aux_sym_344 n₀ h δ := by
    have e : aux_sym_344 n₀ h δ = AuxNs6402.aux_sym_8248 (4 * n₀ + 19) (8 * δ + h + 6 * n₀ + 16) := by rw [aux_sym_344, aux_eq_lem_5002]
    rw [e]
    exact (al.2.2 (4 * n + 8 + 11) (4 * n₀ + 19) S (8 * δ + h + 6 * n₀ + 16)).2.1 (by omega) (by omega)
  have h_step_50472 : ((AuxNs6402.aux_sym_8248 (4 * n + 8 + 11) S : ℕ) : ℝ) ≤ ((aux_sym_344 n₀ h δ : ℕ) : ℝ) := Nat.cast_le.mpr h_step_8953
  have h_step_18917 : T ^ (1 / (S : ℝ)) ≤ T ^ ((1 : ℝ) / h) := by
    apply Real.rpow_le_rpow_of_exponent_le hT
    apply one_div_le_one_div_of_le (by exact_mod_cast hh)
    exact Nat.cast_le.mpr (by omega)
  have h0 : (0 : ℝ) ≤ T ^ (1 / (S : ℝ)) := Real.rpow_nonneg (by linarith) _
  have h_step_51736 : (0 : ℝ) ≤ ((aux_sym_344 n₀ h δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul h_step_50472 h_step_18917 h0 h_step_51736
  exact absurd (lt_of_le_of_lt (le_trans h_step_45713 hm) hcard) (lt_irrefl _)
end

end MvpolyPolyNs63

theorem aux_lem_23488 (al : AuxNs6402.auxDef_9491) (h_step_51152 : AuxNs1566.K.aux_sym_3765) (aux_sym_4323 : auxDef_8018) : aux_sym_1448 := MvpolyPolyNs63.aux_lem_23488 al h_step_51152 aux_sym_4323

end AuxNs3786
