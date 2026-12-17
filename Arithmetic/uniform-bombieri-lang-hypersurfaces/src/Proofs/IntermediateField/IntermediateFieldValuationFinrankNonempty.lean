import Proofs.Derivation.DerivationSubalgebraComplex
import Proofs.Galois.GaloisMvpolyRingHom2

noncomputable section

open Set aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_279
open AuxNs5459 (aux_sym_1914 AuxNs4911)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem aux_nonempty_lem_40 {d : ℕ} (y : Fin d → K)
    [FiniteDimensional (IntermediateField.adjoin k (range y)) K] : Nonempty (AuxNs400 k K) := by
  classical
  set L := IntermediateField.adjoin k (range y)
  let B := Module.finBasis L K
  let g : Fin (d + Module.finrank L K) → K := Sum.elim y (fun i => (B i : K)) ∘ finSumFinEquiv.symm
  let x : Fin (d + Module.finrank L K + 1) → K := Fin.cons 1 fun i => if g i = 0 then 1 else g i
  refine ⟨⟨_, x, rfl, fun b => ?_, ?_⟩⟩
  · refine Fin.cases one_ne_zero (fun i => ?_) b
    simp only [x, Fin.cons_succ]
    split_ifs with h
    exacts [one_ne_zero, h]
  set F := IntermediateField.adjoin k (range x)
  have hg : ∀ i, g i ∈ F := by
    intro i
    by_cases h : g i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  have hy : ∀ a, y a ∈ F := fun a => by simpa [g] using hg (finSumFinEquiv (Sum.inl a))
  have hB : ∀ i, (B i : K) ∈ F := fun i => by simpa [g] using hg (finSumFinEquiv (Sum.inr i))
  have hL : L ≤ F := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hy a)
  refine eq_top_iff.2 fun z _ => ?_
  rw [← B.sum_repr z]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hL (B.repr z i).2) (hB i)

private theorem intermediate_field_lem_68 {d : ℕ} (w : Fin d → K) :
    IntermediateField.adjoin k (range (Fin.cons 0 (Fin.cons 1 w) : Fin (d + 2) → K)) =
      IntermediateField.adjoin k (range w) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun p => ?_) a) a
    · simp
    · simp
    · simpa using IntermediateField.subset_adjoin k (range w) ⟨p, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨p.succ.succ, by simp⟩

private def auxDef_9917 {d n : ℕ} {y : Fin d → K} {ι : Type} (A : AuxStruct20 k y n) (t : ι → K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ ι → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.aux_sym_10069 b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.aux_sym_10069 b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => t i

private theorem mem_of_subalgebra_lem_10 {d n : ℕ} {y : Fin d → K} {ι : Type} (A : AuxStruct20 k y n) (t : ι → K)
    (R : Subalgebra k K) (h : ∀ i, auxDef_9917 A t i ∈ R) : A.AuxNs1035 R ∧ ∀ i, t i ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))⟩

section Points
variable [Algebra k ℂ] {R : Subalgebra k K}

private theorem aux_lem_585 (φ : aux_sym_7939 R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [aux_sym_7939.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem aux_lem_531 (φ : aux_sym_7939 R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [aux_sym_7939.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

private theorem aux_lem_319 (φ : aux_sym_7939 R) : φ.val (1 : K) = 1 := by
  simp only [aux_sym_7939.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private theorem aux_sym_290 (φ : aux_sym_7939 R) : φ.val (0 : K) = 0 := by
  simp only [aux_sym_7939.val, R.zero_mem, ↓reduceDIte]
  exact map_zero (show R →ₐ[k] ℂ from φ)

private theorem aux_lem_253 (φ : aux_sym_7939 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 := by
  intro h
  have := aux_lem_585 φ hs hs'
  rw [mul_inv_cancel₀ h0, aux_lem_319, h, zero_mul] at this
  exact one_ne_zero this

private theorem aux_eq_lem_12645 {d : ℕ} (w : Fin d → K) (φ : aux_sym_7939 R) :
    aux_sym_1914 (φ.aux_sym_317 (Fin.cons 0 (Fin.cons 1 w) : Fin (d + 2) → K)) = 1 + aux_sym_1914 (φ.aux_sym_317 w) := by
  simp only [aux_sym_1914, aux_sym_7939.aux_sym_317, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, aux_sym_290, aux_lem_319]
  simp

end Points

private theorem norm_le_of_subalgebra_complex_lem [Algebra k ℂ] {n d d' : ℕ} {y' : Fin d' → K} {y : Fin (d + 2) → K}
    (A : AuxStruct20 k y' n) {R : Subalgebra k K} (hR : AuxNs377 R) (hy : ∀ a, y a ∈ R) (hw : ∀ i, A.w i ∈ R) {s : K}
    {e : ℕ} (hs : s ∈ R) (hdom : ∀ i, AuxNs4911 k (fun a => y a ^ e) (s * (A.w ∘ A.o) i)) :
    ∃ C : ℝ, ∀ φ : aux_sym_7939 R, ‖φ.val s‖ ^ 2 * (1 + aux_sym_1914 (φ.aux_sym_317 A.auxDef_261)) ≤ C * aux_sym_1914 (φ.aux_sym_317 y) ^ e := by
  choose B hB using fun i : Fin (n + 1) => hR (Fin (d + 2)) (fun a => y a ^ e) (s * A.w (A.o i))
    (fun a => R.pow_mem (hy a) e) (R.mul_mem hs (hw _)) (hdom i)
  refine ⟨(∑ i, |B i|) * (d + 2), fun φ => ?_⟩
  have aux_sym_7047 : aux_sym_1914 (φ.aux_sym_317 fun a => y a ^ e) ≤ (d + 2) * aux_sym_1914 (φ.aux_sym_317 y) ^ e := by
    calc aux_sym_1914 (φ.aux_sym_317 fun a => y a ^ e) = ∑ a, (‖φ.val (y a)‖ ^ 2) ^ e := by
          simp only [aux_sym_1914, aux_sym_7939.aux_sym_317, aux_lem_531 φ (hy _), norm_pow, ← pow_mul, mul_comm]
      _ ≤ ∑ _a : Fin (d + 2), aux_sym_1914 (φ.aux_sym_317 y) ^ e := Finset.sum_le_sum fun a _ =>
          pow_le_pow_left₀ (by positivity) (Finset.single_le_sum (f := fun a => ‖φ.aux_sym_317 y a‖ ^ 2)
            (fun a _ => by positivity) (Finset.mem_univ a)) e
      _ = (d + 2) * aux_sym_1914 (φ.aux_sym_317 y) ^ e := by simp
  have hN : 0 ≤ aux_sym_1914 (φ.aux_sym_317 fun a => y a ^ e) := Finset.sum_nonneg fun _ _ => by positivity
  have hsum : ‖φ.val s‖ ^ 2 * (1 + aux_sym_1914 (φ.aux_sym_317 A.auxDef_261)) = ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 := by
    simp only [aux_lem_585 φ hs (hw _), norm_mul, mul_pow, ← Finset.mul_sum]
    rw [Fin.sum_univ_succ, A.one, aux_lem_319, norm_one, one_pow]
    rfl
  rw [hsum]
  calc ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 ≤ ∑ i, |B i| * aux_sym_1914 (φ.aux_sym_317 fun a => y a ^ e) :=
        Finset.sum_le_sum fun i _ => (hB i φ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN)
    _ = (∑ i, |B i|) * aux_sym_1914 (φ.aux_sym_317 fun a => y a ^ e) := by rw [Finset.sum_mul]
    _ ≤ (∑ i, |B i|) * ((d + 2) * aux_sym_1914 (φ.aux_sym_317 y) ^ e) :=
        mul_le_mul_of_nonneg_left aux_sym_7047 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = (∑ i, |B i|) * (d + 2) * aux_sym_1914 (φ.aux_sym_317 y) ^ e := by ring

private theorem of_subalgebra_complex_lem_6 [Algebra k ℂ] {n d : ℕ} {R : Subalgebra k K} (U : aux_sym_2191 (aux_sym_7939 R) n) (ξ : Fin n → K)
    (y : Fin (d + 2) → K) {s : K} {e : ℕ} {C : ℝ} (hp : U.p = aux_sym_7939.aux_sym_317 ξ) (aux_sym_3024 : U.AuxNs3221 (aux_sym_7939.val s))
    (aux_sym_8036 : U.Ω.Nonempty) (hs : ∀ φ : aux_sym_7939 R, φ.val s ≠ 0) (hy : ∀ φ : aux_sym_7939 R, 1 ≤ aux_sym_1914 (φ.aux_sym_317 y))
    (hC : ∀ φ : aux_sym_7939 R, ‖φ.val s‖ ^ 2 * (1 + aux_sym_1914 (φ.aux_sym_317 ξ)) ≤ C * aux_sym_1914 (φ.aux_sym_317 y) ^ e) :
    U.aux_sym_7037 ((e : ℝ) • aux_sym_18 (aux_sym_7939.aux_sym_317 y) - U.α) := by
  classical
  refine ⟨1, one_pos, U.Ω.indicator (aux_sym_7939.val s), ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _, C,
    fun x hx => ?_⟩, ?_⟩
  · exact (aux_sym_3024.1 O σ hσ).congr fun ζ hζ => by simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1]
  · rw [indicator_of_mem hx]
    have hN : 0 < aux_sym_1914 (aux_sym_7939.aux_sym_317 y x) := lt_of_lt_of_le one_pos (hy x)
    have hP : 0 < 1 + aux_sym_1914 (U.p x) := by
      have : 0 ≤ aux_sym_1914 (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have aux_sym_4200 : Real.exp ((((1 : ℕ) : ℝ) • ((e : ℝ) • aux_sym_18 (aux_sym_7939.aux_sym_317 y) - U.α) : aux_sym_7939 R → ℝ) x) =
        aux_sym_1914 (aux_sym_7939.aux_sym_317 y x) ^ e / (1 + aux_sym_1914 (U.p x)) := by
      simp only [Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, aux_sym_18, aux_sym_2191.α, one_mul]
      rw [Real.exp_sub, Real.exp_log hP, Real.exp_nat_mul, Real.exp_log hN]
    rw [aux_sym_4200, mul_div_assoc', le_div_iff₀ hP, hp]
    exact hC x
  · obtain ⟨x, hx⟩ := aux_sym_8036
    intro h0
    have := congr_fun h0 x
    rw [indicator_of_mem hx] at this
    exact hs x this

private theorem aux_le_lem_10281 (O : ValuationSubring K) {r r' : ℕ} (w₂ : Fin r → K) (w₃ : Fin r' → K)
    (l₂ : Fin r) (l₃ : Fin r') (Z : K) (h₂ : w₂ l₂ ≠ 0) (h₃ : w₃ l₃ ≠ 0) (aux_sym_5944 : Z ≠ 0)
    (h_step_56207 : ∀ j, w₃ j / w₃ l₃ ∈ O) (hq : w₃ l₃ / w₂ l₂ / Z ∈ O)
    (hdom : ∃ l', ∀ l, O.valuation (w₂ l) ≤ O.valuation (w₃ l')) : 1 ≤ O.valuation Z := by
  obtain ⟨l', hl'⟩ := hdom
  have h₁ : O.valuation (w₂ l₂) ≤ O.valuation (w₃ l₃) := by
    refine (hl' l₂).trans ?_
    calc O.valuation (w₃ l') = O.valuation (w₃ l' / w₃ l₃) * O.valuation (w₃ l₃) := by
          rw [← map_mul, div_mul_cancel₀ _ h₃]
      _ ≤ 1 * O.valuation (w₃ l₃) := mul_le_mul_left ((O.valuation_le_one_iff _).2 (h_step_56207 l')) _
      _ = O.valuation (w₃ l₃) := one_mul _
  have h₂ : O.valuation (w₃ l₃) ≤ O.valuation (w₃ l₃) * O.valuation Z := by
    calc O.valuation (w₃ l₃) = O.valuation (w₃ l₃ / w₂ l₂ / Z) * (O.valuation (w₂ l₂) * O.valuation Z) := by
          rw [← map_mul, ← map_mul]; congr 1; field_simp
      _ ≤ 1 * (O.valuation (w₃ l₃) * O.valuation Z) :=
          mul_le_mul' ((O.valuation_le_one_iff _).2 hq) (mul_le_mul_left h₁ _)
      _ = O.valuation (w₃ l₃) * O.valuation Z := one_mul _
  exact (le_mul_iff_one_le_right (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h₃))).1 h₂

theorem aux_lem_14653 : auxDef_11433 := by
  intro hG h_step_44322 h_step_30899 h_step_42902 h_step_5812 h_step_41562 h_step_39657 aux_sym_9179 k K _ _ _ _ n E j e P D hn hfin hP
  have : CharZero k := (algebraMap k ℂ).charZero
  have := hfin
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range (P.w 4))) K :=
    Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨hm, aux_sym_8036, hdom, h_step_5677⟩ := hP
  obtain ⟨aux_sym_9087, h_step_34045⟩ := ((hG.aux_sym_1508 k K n).2 D).1 P.len (P.w 4) halg
  have aux_sym_6778 : HasTrdeg2 k K n := ⟨_, h_step_34045⟩
  have h_step_6774 : Nonempty (AuxNs400 k K) := aux_nonempty_lem_40 (P.w 4)
  obtain ⟨A, a, l, h_step_34073⟩ := h_step_44322 k K n P h_step_6774 aux_sym_6778 aux_sym_8036 hdom
  obtain ⟨c, h_step_3722, h_step_13904, h_step_39049⟩ := h_step_30899 k K n P A a l h_step_34073
  have h_step_4656 : aux_sym_211 A.D (P.w 4 ∘ aux_sym_9087) ≠ 0 := (((hG.aux_sym_1508 k K n).2 A.D).2.1 aux_sym_6778 _).1 h_step_34045
  let y : Fin (P.len + 2) → K := Fin.cons 0 (Fin.cons 1 (P.w 4))
  have h_step_3772 : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := by
    rw [intermediate_field_lem_68]; exact halg
  obtain ⟨s, e', hs, h_step_13085⟩ := hG.aux_sym_7269 k K P.len (n + 1) y (A.w ∘ A.o) (by simp [y]) h_step_3772
  obtain ⟨T, hT⟩ := h_step_5677 n A.auxDef_261
  let t : (Fin 5 × Fin P.len) ⊕ (Fin 5 × Fin P.len) ⊕ T ⊕ Fin 3 → K :=
    Sum.elim (fun p => P.w p.1 p.2) (Sum.elim (fun p => (P.w p.1 p.2)⁻¹)
      (Sum.elim (fun x => (x : K)) ![s, s⁻¹, (aux_sym_211 A.D (P.w 4 ∘ aux_sym_9087))⁻¹]))
  obtain ⟨R, U, hU, hu⟩ := hG.aux_sym_2615 k K _ n A.auxDef_261 A.D (auxDef_9917 A t) h_step_6774 A.basis A.dual
  obtain ⟨h_step_17833, ht⟩ := mem_of_subalgebra_lem_10 A t R hu
  have h_step_25227 : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R := fun i l => ⟨ht (.inl (i, l)), ht (.inr (.inl (i, l)))⟩
  have h_step_2664 : s ∈ R := ht (.inr (.inr (.inr 0)))
  have h_step_4875 : s⁻¹ ∈ R := ht (.inr (.inr (.inr 1)))
  have h_step_35353 : (aux_sym_211 A.D (P.w 4 ∘ aux_sym_9087))⁻¹ ∈ R := ht (.inr (.inr (.inr 2)))
  obtain ⟨⟨B, h_step_47203, aux_sym_6395⟩, h_step_17637, h_step_20461⟩ :=
    hT A.D R U hU A.basis (fun x hx => ht (.inr (.inr (.inl ⟨x, hx⟩)))) h_step_25227
  have h_step_3370 := h_step_39657 k K n c P A a l R U h_step_34073 h_step_3722 h_step_13904 h_step_39049 h_step_17833 h_step_25227 hU hm B hn h_step_47203 aux_sym_6395 h_step_17637
  have hyR : ∀ i, y i ∈ R := fun i => Fin.cases (by simp [y]) (fun i => Fin.cases (by simp [y])
    (fun p => by simpa [y] using (h_step_25227 4 p).1) i) i
  obtain ⟨C, hC⟩ := norm_le_of_subalgebra_complex_lem A hU.aux_sym_5639 hyR h_step_17833.1 h_step_2664 h_step_13085
  have h_step_36865 : ∀ φ : aux_sym_7939 R, 0 ≤ aux_sym_1914 (φ.aux_sym_317 (P.w 4)) := fun φ => Finset.sum_nonneg fun _ _ => by positivity
  have h_step_3403 : aux_sym_18 (aux_sym_7939.aux_sym_317 (R := R) y) = P.aux_sym_7269 := funext fun φ => by
    exact congrArg Real.log (aux_eq_lem_12645 (P.w 4) φ)
  have h_step_34892 : U.aux_sym_7037 ((e' : ℝ) • P.aux_sym_7269 - U.α) := h_step_3403 ▸ of_subalgebra_complex_lem_6 U A.auxDef_261 y hU.proj (hU.aux_sym_11016 s h_step_2664)
    hU.aux_sym_645.2.nonempty (fun φ => aux_lem_253 φ h_step_2664 h_step_4875 hs)
    (fun φ => by rw [aux_eq_lem_12645 (P.w 4) φ]; linarith [h_step_36865 φ]) hC
  have h_step_36575 : U.Le 0 P.aux_sym_7269 := ⟨0, fun φ _ => by
    simp only [Pi.zero_apply, add_zero, AuxNs28.aux_sym_7269]; exact Real.log_nonneg (by linarith [h_step_36865 φ])⟩
  set M := j * P.m + e * E with hM
  have hm' : (P.m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have htarget : target A P a U c M j e 1 =
      (M : ℝ) • (aux_decl_386 A U c (auxDef_8304 A a) - P.ψ) + (e : ℝ) • ((E : ℝ) • P.ψ - P.aux_decl_202 4) + P.aux_sym_7269 := by
    funext φ
    simp only [target, AuxNs28.ψ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM]
    push_cast
    field_simp
    ring
  have h_step_26297 : U.aux_sym_7037 (target A P a U c M j e 1) := by
    rw [htarget]; exact h_step_5812 n e' M e (aux_sym_7939 R) U _ _ _ hU.aux_sym_645 h_step_3370.1 h_step_20461 h_step_36575 h_step_34892
  have hind := (hG.projection k K n R U A.auxDef_261 (P.w 4 ∘ aux_sym_9087) A.D hU (fun i => (h_step_25227 4 _).1) h_step_4656 h_step_35353).1
  obtain ⟨g, hg, hg0⟩ := h_step_41562 n P.len (aux_sym_7939 R) U (fun i => aux_sym_7939.val (P.w 4 i)) aux_sym_9087 _ hU.aux_sym_645
    (fun i => hU.aux_sym_11016 _ (h_step_25227 4 i).1) hind (h_step_3370.2 M j e 1).1 h_step_26297
  have h_step_28043 : target A P a U c M j e 1 + ((n : ℝ) + 1) •
      (fun φ => Real.log (1 + aux_sym_273 (fun i => aux_sym_7939.val (P.w 4 i)) φ)) = target A P a U c M j e (n + 2) := by
    funext φ
    have aux_sym_6589 : (fun i => aux_sym_7939.val (P.w 4 i) φ) = aux_sym_7939.aux_sym_317 (P.w 4) φ := rfl
    simp only [target, AuxNs28.aux_sym_7269, aux_sym_273, aux_sym_6589, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [h_step_28043] at hg
  obtain ⟨f, hf, aux_sym_4336⟩ := aux_sym_9179 k K n c P A a l R U h_step_34073 h_step_3722 h_step_13904 h_step_39049 h_step_17833 h_step_25227 hU hm (M + 1) j e (n + 2)
    ⟨g, (h_step_3370.2 M j e (n + 2)).2 hg, hg0⟩
  obtain ⟨cc, hcc, hlv⟩ := ((hG.aux_sym_1508 k K n).2 A.D).2.2 D
  refine ⟨f * cc ^ (M + 1), mul_ne_zero hf (pow_ne_zero _ hcc), fun O hO => ?_⟩
  obtain ⟨aux_sym_3389, aux_sym_989⟩ := h_step_3722.1 O hO
  have hz := fun i => (A.aux_sym_7565 aux_sym_3389).2.mem i
  obtain ⟨u, hu1, hu2⟩ := h_step_42902 k K n (A.z aux_sym_3389) (a aux_sym_3389) A.D O (fun i => ⟨aux_sym_989 _ (hz i).1, (hz i).2⟩)
  refine ⟨u, fun hd => hu1 ?_, fun aux_sym_1942 hB1 h_step_28211 aux_sym_7933 p => ?_⟩
  · obtain ⟨hl, -, hq, -⟩ := h_step_34073 aux_sym_3389
    exact aux_le_lem_10281 O (P.w 2) (P.w 3) (l aux_sym_3389 2) (l aux_sym_3389 3) _ (hl 2).1 (hl 3).1
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz i).2) (fun j => aux_sym_989 _ ((hl 3).2 j)) (aux_sym_989 _ hq) hd
  · obtain ⟨l', hl'⟩ := aux_sym_4336 O aux_sym_3389 aux_sym_989 aux_sym_1942 hB1 h_step_28211 aux_sym_7933 p
    refine ⟨l', ?_⟩
    have aux_sym_6589 : O.valuation (auxDef_8304 A a aux_sym_3389) = O.valuation (auxDef_13294 A.D u) := hu2.symm
    calc O.valuation (P.w 0 aux_sym_7933 ^ j * P.w 4 p ^ e * (f * cc ^ (M + 1)))
        = O.valuation (P.w 0 aux_sym_7933 ^ j * P.w 4 p ^ e * f) * O.valuation cc ^ (M + 1) := by
          rw [← mul_assoc, map_mul, map_pow]
      _ ≤ O.valuation (P.w 1 l') ^ j * aux_sym_1942 ^ (n + 2) * O.valuation (auxDef_8304 A a aux_sym_3389) ^ (M + 1) *
          O.valuation cc ^ (M + 1) := mul_le_mul_left hl' _
      _ = O.valuation (P.w 1 l') ^ j * aux_sym_1942 ^ (n + 2) * O.valuation (auxDef_13294 D u) ^ (M + 1) := by
          rw [hlv u, aux_sym_6589, map_mul, mul_pow, mul_assoc, mul_comm (O.valuation cc ^ (M + 1))]

end aux_sym_5167.aux_sym_7962.Cone
