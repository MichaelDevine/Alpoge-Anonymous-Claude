import Proofs.MvPolynomial.MvpolyMatrixComplex76

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_2962
open Matrix Filter Topology aux_sym_9078.AuxNs20 MvPolynomial

variable {g r K : ℕ}

def aux_sym_10153 (M : ℕ) (aux_sym_2730 : Fin g → ℤ) (m : Fin r → ℤ) (n : Fin g → ℤ) : Fin (g + r) → ℂ :=
  Fin.addCases (fun i => (n i : ℂ) - aux_sym_2730 i / M) fun j => (m j : ℂ)

def complexNormExpDef_11 (M : ℕ) (φ : AuxNs4330 (g + r) → ℂ) : Prop :=
  ∃ (aux_sym_2730 : Fin g → ℤ) (m : Fin r → ℤ) (co : (Fin g → ℤ) → ℂ), (∀ j, m j = 0 ∨ m j = 1) ∧ (∀ n, ‖co n‖ ≤ 1) ∧
    ∀ T, φ T = ∑' n, co n * Complex.exp (2 * Real.pi * Complex.I * ((aux_sym_10153 M aux_sym_2730 m n ⬝ᵥ T *ᵥ aux_sym_10153 M aux_sym_2730 m n) / 2))

theorem complex_analytic_eq_of_norm_lem (ha : complexNormDef_34) (M : ℕ) (hM : 0 < M) (w : Fin K → Fin (g + r) → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) (aux_sym_2730 : Fin g → ℤ) (m : Fin r → ℤ) (co : (Fin g → ℤ) → ℂ)
    (aux_sym_8282 : ∀ n, ‖co n‖ ≤ 1) (c : ℝ) (hc : 0 < c) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (aux_sym_8398 ζ) = ∑' n, co n * Complex.exp
      (2 * Real.pi * Complex.I * ((aux_sym_10153 M aux_sym_2730 m n ⬝ᵥ aux_sym_358 w ζ *ᵥ aux_sym_10153 M aux_sym_2730 m n) / 2))) ∧
      ∀ q ∈ closure (aux_sym_8398 '' {ζ | AuxNs1402 c (aux_sym_358 w ζ)}), AnalyticAt ℂ F q := by
  classical
  obtain ⟨F, h1, h2⟩ := aux_sym_4881.aux_sym_3533 ha M hM w hw (Fin.addCases aux_sym_2730 fun _ => 0)
    (fun n => if (fun j => n (Fin.natAdd g j)) = m then co fun i => n (Fin.castAdd r i) else 0)
    (fun n => by split_ifs; exacts [aux_sym_8282 _, by simp]) c hc
  refine ⟨F, fun ζ => (h1 ζ).trans ?_, h2⟩
  have inj : Function.Injective fun n : Fin g → ℤ => (Fin.addCases n m : Fin (g + r) → ℤ) := fun n n' e =>
    funext fun i => by simpa using congrFun e (Fin.castAdd r i)
  rw [← inj.tsum_eq]
  · refine tsum_congr fun n => ?_
    have : (fun a => (((Fin.addCases n m : Fin (g + r) → ℤ) a : ℤ) : ℂ) -
        ((Fin.addCases aux_sym_2730 fun _ => 0 : Fin (g + r) → ℤ) a : ℤ) / M) = aux_sym_10153 M aux_sym_2730 m n := by
      funext a
      induction a using Fin.addCases <;> simp [aux_sym_10153]
    rw [this]
    simp
  · intro n hn
    have : (fun j => n (Fin.natAdd g j)) = m := by
      by_contra k
      exact hn (by simp [k])
    refine ⟨fun i => n (Fin.castAdd r i), funext fun a => ?_⟩
    induction a using Fin.addCases <;> simp [← this]

def aux_sym_9982 (K : ℕ) (p : Fin r × Fin r) : Fin (K + r * r) := Fin.natAdd K (finProdFinEquiv p)
def aux_sym_178 (b : Bool) : ℤ := cond b 1 (-1)
def aux_sym_1797 (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : AuxNs4330 r :=
  Matrix.of fun a b => (aux_sym_178 (s (a, b)) : ℂ) * ζ (aux_sym_9982 K (a, b))
def aux_sym_98 (ζ : Fin (K + r * r) → ℂ) : Fin K → ℂ := fun j => ζ (Fin.castAdd _ j)
def AuxStruct291 (w : Fin K → Fin (g + r) → ℤ) (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : AuxNs4330 (g + r) :=
  aux_sym_358 w (aux_sym_98 ζ) + aux_decl_458 g (aux_sym_1797 s ζ + (aux_sym_1797 s ζ)ᵀ)
def auxDef_157 (k : ℕ) (w : Fin K → Fin (g + r) → ℤ) (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : Prop :=
  (∀ i j, aux_sym_358 w (aux_sym_98 ζ) (Fin.natAdd g i) (Fin.natAdd g j) = if i = j then aux_sym_43 k (aux_sym_358 w (aux_sym_98 ζ)) else 0) ∧
    (aux_sym_1797 s ζ).IsSymm

theorem aux_eq_lem_9521 (b : Bool) : (aux_sym_178 b : ℂ) * aux_sym_178 b = 1 := by cases b <;> simp [aux_sym_178]

theorem complex_lem_153 (w : Fin K → Fin (g + r) → ℤ) (a b : Fin (g + r)) :
    AuxNs2328 fun ζ : Fin (K + r * r) → ℂ => aux_sym_358 w (aux_sym_98 ζ) a b := by
  have := sum_mem_of_complex_finset_lem_10 Finset.univ _ fun j => (complex_lem_183 (K := K + r * r) (Fin.castAdd _ j)).mul (w j a * w j b)
  simpa [aux_sym_358, aux_sym_98, mul_comm] using this

theorem complex_lem_174 (s : Fin r × Fin r → Bool) (a b : Fin r) : AuxNs2328 fun ζ : Fin (K + r * r) → ℂ => aux_sym_1797 s ζ a b :=
  (complex_lem_183 _).mul _

theorem le_of_complex_lem_71 (h0 : mvpolyComplexAnalyticDef_3) (ha : complexNormDef_34) (M : ℕ) (hM : 0 < M) (δ : ℕ) (ι L κ β : Type) [Fintype ι] [Fintype L]
    [Fintype κ] [Fintype β] {α : Type} [Fintype α] (θ : AuxNs4330 (g + r) → α → ℂ) (hθ : ∀ k, complexNormExpDef_11 M fun T => θ T k)
    {ε : ℝ} (hε : 0 < ε) (w : Fin K → Fin (g + r) → ℤ) (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a)
    (hi : Function.Injective (aux_sym_358 w)) (s : Fin r × Fin r → Bool) (k : ℕ) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    AuxNs5826 δ ι L κ β θ ε (AuxStruct291 w s '' {ζ | auxDef_157 k w s ζ ∧ AuxNs1402 c (aux_sym_358 w (aux_sym_98 ζ)) ∧
      ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ B}) := by
  have l1 : ∀ p : Fin (g + r) × Fin (g + r), AuxNs2328 fun ζ => aux_sym_261 (AuxStruct291 w s ζ) p := by
    rintro ⟨a, b⟩
    refine (complex_lem_153 w a b).add (ψ := fun ζ => aux_decl_458 g (aux_sym_1797 s ζ + (aux_sym_1797 s ζ)ᵀ) a b) ?_
    induction a using Fin.addCases with
    | left a => simpa only [aux_eq_zero_lem_349] using complex_lem_16
    | right i =>
      induction b using Fin.addCases with
      | left b => simpa only [aux_eq_zero_lem_1420] using complex_lem_16
      | right j =>
        simp only [aux_eq_lem_16150]
        exact (complex_lem_174 s i j).add (complex_lem_174 s j i)
  choose aux_sym_7419 hB using l1
  choose C1 aux_sym_9197 using fun p : Fin r × Fin r => (complex_lem_153 w (Fin.natAdd g p.1) (Fin.natAdd g p.2)).aux_sym_60
    ((sum_mem_of_complex_finset_lem_10 Finset.univ _ fun a : Fin g => complex_lem_153 w (Fin.castAdd r a) (Fin.castAdd r a)).mul
      (if p.1 = p.2 then k else 0))
  choose aux_sym_2246 aux_sym_2752 using fun p : Fin r × Fin r => (complex_lem_174 (K := K) s p.2 p.1).aux_sym_60 (complex_lem_174 s p.1 p.2)
  have con : ∀ ζ, aux_sym_378 (Sum.elim C1 aux_sym_2246) ζ =
      Sum.elim (fun p : Fin r × Fin r => if p.1 = p.2 then k * Complex.I else 0) 0 ↔ auxDef_157 k w s ζ := by
    intro ζ
    rw [funext_iff, Sum.forall, auxDef_157, Matrix.IsSymm.ext_iff, Prod.forall, Prod.forall]
    refine and_congr (forall₂_congr fun i j => ?_) (forall₂_congr fun i j => ?_)
    · simp only [aux_sym_378, Sum.elim_inl, ← aux_sym_9197, aux_sym_43]
      split_ifs
      · push_cast
        constructor <;> intro h <;> linear_combination h
      · simp
    · simp only [aux_sym_378, Sum.elim_inr, ← aux_sym_2752, Pi.zero_apply, sub_eq_zero]
  have aux_sym_4960 : ∀ ζ, (AuxStruct291 w s ζ).IsSymm := fun ζ => by
    refine (aux_lem_3243 _ _).add (Matrix.IsSymm.ext fun a b => ?_)
    induction a using Fin.addCases with
    | left a => rw [aux_eq_zero_lem_349, aux_eq_zero_lem_1420]
    | right i =>
      induction b using Fin.addCases with
      | left b => rw [aux_eq_zero_lem_349, aux_eq_zero_lem_1420]
      | right j => simp [aux_eq_lem_16150, add_comm]
  refine of_complex_analytic_lem h0 δ L κ β θ hε (AuxStruct291 w s) aux_sym_7419 (Sum.elim C1 aux_sym_2246) _ (fun ζ => funext fun p => hB p ζ) aux_sym_4960
    (fun ζ a ζ' b e => ?_) _ B (fun ζ h => ⟨(con ζ).2 h.1, h.2.2⟩) (fun x => ∏ p, x (aux_sym_9982 K p))
    (fun q => Finset.analyticAt_fun_prod _ fun p _ =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (aux_sym_9982 K p)).analyticAt q)
    (fun ζ => Finset.prod_ne_zero_iff.2 fun _ _ => Complex.exp_ne_zero _) fun j => ?_
  · obtain ⟨a1, a2⟩ := (con ζ).1 a
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := (con ζ').1 b
    have e1 : ∀ a b, aux_sym_358 w (aux_sym_98 ζ) (Fin.castAdd r a) b = aux_sym_358 w (aux_sym_98 ζ') (Fin.castAdd r a) b := fun a b => by
      simpa [AuxStruct291, aux_eq_zero_lem_349] using congrFun (congrFun e (Fin.castAdd r a)) b
    have e2 : aux_sym_358 w (aux_sym_98 ζ) = aux_sym_358 w (aux_sym_98 ζ') := by
      ext a b
      induction a using Fin.addCases with
      | left a => exact e1 a b
      | right i =>
        induction b using Fin.addCases with
        | left b => simpa [AuxStruct291, aux_eq_zero_lem_1420] using congrFun (congrFun e (Fin.natAdd g i)) (Fin.castAdd r b)
        | right j => simp only [a1, aux_sym_8407, aux_sym_43, e1]
    funext j
    induction j using Fin.addCases with
    | left j => exact congrFun (hi e2) j
    | right j =>
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective j
      have aux_sym_7858 := congrFun (congrFun e (Fin.natAdd g i)) (Fin.natAdd g j)
      simp only [AuxStruct291, e2, a2.eq, aux_sym_6691.eq, Matrix.add_apply, aux_eq_lem_16150] at aux_sym_7858
      simp only [aux_sym_1797, Matrix.of_apply] at aux_sym_7858
      show ζ (aux_sym_9982 K (i, j)) = ζ' (aux_sym_9982 K (i, j))
      linear_combination (aux_sym_178 (s (i, j)) : ℂ) / 2 * aux_sym_7858 - (ζ (aux_sym_9982 K (i, j)) - ζ' (aux_sym_9982 K (i, j))) * aux_eq_lem_9521 (s (i, j))
  · obtain ⟨aux_sym_2730, m, co, m1, c1, hT⟩ := hθ j
    obtain ⟨F, f1, f2⟩ := complex_analytic_eq_of_norm_lem ha M hM w hw aux_sym_2730 m co c1 c hc
    have : ∀ p : Fin r × Fin r, ∃ n : ℕ, (n : ℂ) = 1 + m p.1 * m p.2 * aux_sym_178 (s p) := fun p => by
      rcases m1 p.1 with a | a <;> rcases m1 p.2 with b | b <;> rw [a, b]
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · cases s p
        · exact ⟨0, by simp [aux_sym_178]⟩
        · exact ⟨2, by simp [aux_sym_178]; norm_num⟩
    choose n hn using this
    have pf : ∀ q, AnalyticAt ℂ (aux_sym_98 : (Fin (K + r * r) → ℂ) → _) q := fun q => AnalyticAt.pi fun j =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.castAdd _ j)).analyticAt q
    refine ⟨fun x => F (aux_sym_98 x) * ∏ p, x (aux_sym_9982 K p) ^ n p, fun ζ => ?_, fun q hq => AnalyticAt.fun_mul
      ((f2 _ (map_mem_closure (continuous_iff_continuousAt.2 fun q => (pf q).continuousAt) hq ?_)).comp (pf q))
      (Finset.analyticAt_fun_prod _ fun p _ =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (aux_sym_9982 K p)).analyticAt q).fun_pow _)⟩
    · show F (aux_sym_8398 (aux_sym_98 ζ)) * _ = _
      rw [f1, show θ (AuxStruct291 w s ζ) j = _ from hT _, ← tsum_mul_right, ← tsum_mul_right]
      refine tsum_congr fun a => ?_
      simp only [aux_sym_8398, ← Complex.exp_nat_mul, ← Complex.exp_sum, mul_assoc (co a), ← Complex.exp_add, hn, AuxStruct291,
        add_mulVec, dotProduct_add, sum_eq_of_complex_lem_67]
      congr 2
      have e : ∑ i, ∑ j, aux_sym_10153 M aux_sym_2730 m a (Fin.natAdd g i) * (aux_sym_1797 s ζ + (aux_sym_1797 s ζ)ᵀ) i j * aux_sym_10153 M aux_sym_2730 m a (Fin.natAdd g j) =
          2 * ∑ p : Fin r × Fin r, m p.1 * m p.2 * aux_sym_178 (s p) * ζ (aux_sym_9982 K p) := by
        simp only [aux_sym_10153, Fin.addCases_right, Matrix.add_apply, transpose_apply, mul_add, add_mul,
          Finset.sum_add_distrib, aux_sym_1797, Matrix.of_apply, Fintype.sum_prod_type, two_mul]
        congr 1
        · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [e, add_div, mul_add, add_assoc, mul_div_cancel_left₀ _ two_ne_zero, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    · rintro _ ⟨ζ, h, rfl⟩
      exact ⟨aux_sym_98 ζ, h.2.1, rfl⟩

theorem of_complex_lem_773 (h0 : mvpolyComplexAnalyticDef_3) (hch : auxDef_11963) (ha : complexNormDef_34) (M : ℕ) (hM : 0 < M) (δ : ℕ) (ι L κ β : Type)
    [Fintype ι] [Fintype L] [Fintype κ] [Fintype β] {α : Type} [Fintype α] (θ : AuxNs4330 (g + r) → α → ℂ)
    (hθ : ∀ k, complexNormExpDef_11 M fun T => θ T k) {ε : ℝ} (hε : 0 < ε) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    AuxNs5826 δ ι L κ β θ ε {T | AuxNs2769 c B T} := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * (g * r) / c + 1 : ℝ)
  have c1 : 0 < min (c / 2) 1 := by positivity
  have c2 : 0 < min c 1 := by positivity
  obtain ⟨n, K, w, B₁, h1, h2, h3⟩ := hch (g + r) (2 * M) _ ((g + 1) / c + k) (by omega) c1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = B + k * (g * B) + 1 := ⟨_, rfl⟩
  have p1 : 0 ≤ k * (g * B) := by positivity
  have aux_sym_1531 : 0 < D := by linarith
  refine of_complex_lem_625 _ (fun x : Fin n × (Fin r × Fin r → Bool) => le_of_complex_lem_71 h0 ha M hM δ ι L κ β θ hθ hε (w x.1)
    (h1 x.1) (h2 x.1) x.2 k (mul_pos c1 c2) (max (D * B₁) D)) _ fun T hT => ?_
  have hT : AuxNs2769 c B T := hT
  let Ω : AuxNs4330 r := Matrix.of fun i j =>
    (T (Fin.natAdd g i) (Fin.natAdd g j) - if i = j then aux_sym_43 k T else 0) / 2
  have h_step_11967 : Ω.IsSymm := Matrix.IsSymm.ext fun i j => by simp [Ω, hT.aux_sym_4960.apply, eq_comm]
  let T' := T - aux_decl_458 g (Ω + Ωᵀ)
  have t1 : ∀ a b, T' (Fin.castAdd r a) b = T (Fin.castAdd r a) b := fun a b => by simp [T', aux_eq_zero_lem_349]
  have t2 : ∀ a b, T' a (Fin.castAdd r b) = T a (Fin.castAdd r b) := fun a b => by simp [T', aux_eq_zero_lem_1420]
  have aux_sym_9222 : aux_sym_43 k T' = aux_sym_43 k T := by simp only [aux_sym_43, t1]
  have aux_sym_8421 : ∀ i j, T' (Fin.natAdd g i) (Fin.natAdd g j) = if i = j then aux_sym_43 k T' else 0 := fun i j => by
    rw [aux_sym_9222]
    simp only [T', h_step_11967.eq, Matrix.sub_apply, aux_eq_lem_16150, Matrix.add_apply]
    simp [Ω]
  have aux_sym_9739 : aux_sym_6666 T' = aux_sym_6666 T := by simp only [aux_sym_6666, t1]
  have aux_sym_7625 : ∀ i j : Fin r, |(if i = j then aux_sym_43 k T else 0).re| ≤ k * (g * B) := fun i j => by
    split_ifs
    · have : (aux_sym_43 k T).re = k * ∑ a, (T (Fin.castAdd r a) (Fin.castAdd r a)).re := by simp [aux_sym_43]
      rw [this, abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg k)
      simpa using Finset.sum_le_sum (s := Finset.univ) fun (a : Fin g) _ => hT.re (Fin.castAdd r a) (Fin.castAdd r a)
    · simpa using p1
  have aux_sym_9945 : AuxNs2769 c D T' := by
    refine ⟨Matrix.IsSymm.ext fun a b => ?_, fun a b => ?_, aux_sym_9739 ▸ hT.lo, aux_sym_9739 ▸ hT.off, aux_sym_9739 ▸ hT.q, by
      simpa only [aux_sym_9739, t1] using hT.v⟩
    · induction a using Fin.addCases with
      | left a => rw [t1, t2, hT.aux_sym_4960.apply]
      | right i =>
        induction b using Fin.addCases with
        | left b => rw [t1, t2, hT.aux_sym_4960.apply]
        | right j => simp only [aux_sym_8421, eq_comm]
    · induction a using Fin.addCases with
      | left a => rw [t1]; linarith [hT.re (Fin.castAdd r a) b]
      | right i =>
        induction b using Fin.addCases with
        | left b => rw [t2]; linarith [hT.re (Fin.natAdd g i) (Fin.castAdd r b)]
        | right j => rw [aux_sym_8421, aux_sym_9222]; linarith [aux_sym_7625 i j]
  obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := sum_le_lem_92 hc k hk T' aux_sym_9945 aux_sym_8421
  have i0 := inv_pos.2 aux_sym_1531
  obtain ⟨i, ζ, aux_sym_7014, aux_sym_619⟩ := h3 (((D⁻¹ : ℝ) : ℂ) • T') (fun a => D⁻¹ * y a) (aux_sym_9945.aux_sym_4960.smul _)
    (fun a => mul_pos i0 (c2.trans_le (aux_sym_2778 a)))
    (fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos i0, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (y2 a b) i0.le)
    (fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos i0, inv_mul_le_iff₀ aux_sym_1531, mul_one]
      exact aux_sym_9945.re a b)
    (fun m => by
      have := mul_le_mul_of_nonneg_left (h_step_28263 m) i0.le
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, Finset.mul_sum] at this ⊢
      convert this using 2 with a _ a _
      · ring
      · exact Finset.sum_congr rfl fun b _ => by ring)
  let s : Fin r × Fin r → Bool := fun p => decide (0 ≤ (Ω p.1 p.2).im)
  let ξ : Fin (K i + r * r) → ℂ := Fin.addCases (fun j => D * ζ j) fun j =>
    aux_sym_178 (s (finProdFinEquiv.symm j)) * Ω (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have x1 : aux_sym_358 (w i) (aux_sym_98 ξ) = T' := by
    ext a b
    have := congrFun (congrFun aux_sym_7014 a) b
    have D1 : (D : ℂ) ≠ 0 := by exact_mod_cast aux_sym_1531.ne'
    simp only [aux_sym_358, aux_sym_98, ξ, Fin.addCases_left, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, Complex.ofReal_inv] at this ⊢
    rw [this, mul_inv_cancel_left₀ D1]
  have aux_sym_9368 : aux_sym_1797 s ξ = Ω := by
    ext a b
    simp only [aux_sym_1797, ξ, aux_sym_9982, Fin.addCases_right, Matrix.of_apply, Equiv.symm_apply_apply, ← mul_assoc, aux_eq_lem_9521, one_mul]
  refine ⟨(i, s), ξ, ⟨⟨x1 ▸ aux_sym_8421, aux_sym_9368 ▸ h_step_11967⟩, fun m => ?_, fun j => ?_⟩, by simp only [AuxStruct291, x1, aux_sym_9368, T', sub_add_cancel]⟩
  · rw [x1, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ c1.le) ((h_step_28263 m).trans_eq ?_)
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (aux_sym_2778 a) (sq_nonneg _)
    · simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]
  · induction j using Fin.addCases with
    | left j =>
      simp only [ξ, Fin.addCases_left, Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos aux_sym_1531]
      exact ⟨mul_nonneg aux_sym_1531.le (aux_sym_619 j).1, le_max_of_le_left (mul_le_mul_of_nonneg_left (aux_sym_619 j).2 aux_sym_1531.le)⟩
    | right j =>
      simp only [ξ, Fin.addCases_right]
      generalize finProdFinEquiv.symm j = p
      have b : |(Ω p.1 p.2).re| ≤ max (D * B₁) D := by
        refine le_max_of_le_right ?_
        have aux_sym_8407 := abs_le.1 (hT.re (Fin.natAdd g p.1) (Fin.natAdd g p.2))
        have aux_sym_6691 := abs_le.1 (aux_sym_7625 p.1 p.2)
        simp only [Ω, Matrix.of_apply, Complex.div_ofNat_re, Complex.sub_re]
        rw [abs_le]
        constructor <;> linarith [aux_sym_8407.1, aux_sym_8407.2, aux_sym_6691.1, aux_sym_6691.2]
      by_cases h : 0 ≤ (Ω p.1 p.2).im
      · have : aux_sym_178 (s p) = 1 := by simp [s, aux_sym_178, h]
        rw [this, Int.cast_one, one_mul]
        exact ⟨h, b⟩
      · have : aux_sym_178 (s p) = -1 := by simp [s, aux_sym_178, h]
        rw [this, Int.cast_neg, Int.cast_one, neg_one_mul, Complex.neg_im, Complex.neg_re, abs_neg]
        exact ⟨by linarith, b⟩

end aux_sym_2832.aux_sym_2962
