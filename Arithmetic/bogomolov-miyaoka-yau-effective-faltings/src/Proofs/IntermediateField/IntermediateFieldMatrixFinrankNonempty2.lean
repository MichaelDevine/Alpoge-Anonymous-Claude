import Proofs.Topology.Continuous4

noncomputable section

open Set aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.aux_sym_7962.AuxNs2938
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

private theorem aux_sym_10156 (O : ValuationSubring K) (hO : ∀ c : k, algebraMap k K c ∈ O) {x : K}
    (hx : IsIntegral k x) : x ∈ O := by
  let _ : Algebra k O := ((algebraMap k K).codRestrict O hO).toAlgebra
  have : IsScalarTower k O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := O))
  rw [← hz]
  exact z.2

private def aux_decl_591 {d n : ℕ} {y : Fin d → K} (A : AuxStruct20 k y n) (t : Fin 3 → K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ Fin 3 → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.aux_sym_10069 b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.aux_sym_10069 b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => t i

private theorem mem_of_subalgebra_lem_25 {d n : ℕ} {y : Fin d → K} (A : AuxStruct20 k y n) (t : Fin 3 → K) (R : Subalgebra k K)
    (h : ∀ i, aux_decl_591 A t i ∈ R) : A.AuxNs1035 R ∧ ∀ i, t i ∈ R :=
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

private theorem aux_lem_253 (φ : aux_sym_7939 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 := by
  intro h
  have := aux_lem_585 φ hs hs'
  rw [mul_inv_cancel₀ h0, aux_lem_319, h, zero_mul] at this
  exact one_ne_zero this

private theorem aux_le_lem_7200 {d : ℕ} {y : Fin (d + 2) → K} (hy1 : y 1 = 1) (φ : aux_sym_7939 R) : 1 ≤ aux_sym_1914 (φ.aux_sym_317 y) := by
  have h := Finset.single_le_sum (f := fun a => ‖φ.aux_sym_317 y a‖ ^ 2) (fun a _ => by positivity) (Finset.mem_univ 1)
  show 1 ≤ ∑ a, ‖φ.aux_sym_317 y a‖ ^ 2
  simpa [aux_sym_7939.aux_sym_317, hy1, aux_lem_319] using h

end Points

private theorem norm_le_of_subalgebra_complex_lem [Algebra k ℂ] {n d : ℕ} {y : Fin (d + 2) → K} (A : AuxStruct20 k y (n + 1))
    {R : Subalgebra k K} (hR : AuxNs377 R) (hy : ∀ a, y a ∈ R) (hw : ∀ i, A.w i ∈ R) {s : K} {e : ℕ} (hs : s ∈ R)
    (hdom : ∀ i, AuxNs4911 k (fun a => y a ^ e) (s * (A.w ∘ A.o) i)) :
    ∃ C : ℝ, ∀ φ : aux_sym_7939 R, ‖φ.val s‖ ^ 2 * (1 + aux_sym_1914 (φ.aux_sym_317 A.auxDef_261)) ≤ C * aux_sym_1914 (φ.aux_sym_317 y) ^ e := by
  choose B hB using fun i : Fin (n + 2) => hR (Fin (d + 2)) (fun a => y a ^ e) (s * A.w (A.o i))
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

theorem aux_lem_2188 : auxDef_1747 := by
  intro h_step_10585 h_step_42853 h_step_41075 aux_sym_9862 h_step_42902 h_step_5197 h_step_38097 h_step_14012 h_step_9855 aux_sym_9179 h_step_54589 h_step_51528 hPos k K _ _ _ _ n d D y hinj hy0
    hy1 hfin j
  have : CharZero k := (algebraMap k ℂ).charZero
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨b, hb⟩ := ((h_step_10585 k K n).2 D).1 (d + 2) y halg
  cases n with
  | zero =>
    have hk : Algebra.IsAlgebraic k K := hb.isEmpty_iff_isAlgebraic.mp inferInstance
    refine ⟨1, one_ne_zero, fun O hO => ⟨Fin.elim0, fun _ i => i.elim0, fun a => ?_⟩⟩
    have hy : y a ∈ O := aux_sym_10156 O hO (hk.isAlgebraic (y a)).isIntegral
    simpa [auxDef_13294, Matrix.det_isEmpty] using pow_le_one' (O.valuation_le_one ⟨y a, hy⟩) j
  | succ n =>
    have aux_sym_6778 : HasTrdeg2 k K (n + 1) := ⟨_, hb⟩
    have h_step_6774 : Nonempty (AuxNs400 k K) := aux_nonempty_lem_40 y
    obtain ⟨A⟩ := h_step_42853 k K (n + 1) d y h_step_6774 aux_sym_6778 hinj hy0 hy1
    obtain ⟨aux_sym_5053, h_step_11398⟩ := ((h_step_10585 k K (n + 1)).2 A.D).1 (d + 2) y halg
    have h_step_4656 : aux_sym_211 A.D (y ∘ aux_sym_5053) ≠ 0 := (((h_step_10585 k K (n + 1)).2 A.D).2.1 aux_sym_6778 _).1 h_step_11398
    obtain ⟨c, hc⟩ := h_step_41075 k K (n + 1) (d + 2) y A hinj
    obtain ⟨s, e, hs, hdom⟩ := aux_sym_9862 k K d (n + 1 + 1) y (A.w ∘ A.o) hy1 halg
    obtain ⟨R, U, hU, hu⟩ := h_step_5197 k K _ (n + 1) A.auxDef_261 A.D (aux_decl_591 A ![(aux_sym_211 A.D (y ∘ aux_sym_5053))⁻¹, s, s⁻¹]) h_step_6774
      A.basis A.dual
    obtain ⟨h_step_17833, ht⟩ := mem_of_subalgebra_lem_25 A _ R hu
    have hyR : ∀ a, y a ∈ R := fun a => (h_step_17833.2.1 a).1
    have h_step_36678 := h_step_9855 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_step_17833 hU
    obtain ⟨N, aux_sym_1749, T, hcov, hdisc⟩ := h_step_14012 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_step_17833 hU
    have h_step_53066 := h_step_51528 (n + 1) d N c (aux_sym_7939 R) U (aux_sym_7939.aux_sym_317 y) (A.aux_sym_257 U c) T _ _ hU.aux_sym_645 h_step_36678.1
      (h_step_36678.2 N aux_sym_1749 T hcov hdisc)
    have hindep := (h_step_38097 k K (n + 1) R U A.auxDef_261 (y ∘ aux_sym_5053) A.D hU (fun i => hyR _) h_step_4656 (ht 0)).1
    have hpos := hPos n d (aux_sym_7939 R) U (aux_sym_7939.aux_sym_317 y) (A.aux_sym_257 U c) aux_sym_5053 hU.aux_sym_645 hU.aux_sym_9227.isOpen h_step_36678.1 hindep h_step_53066
    obtain ⟨C, hC⟩ := norm_le_of_subalgebra_complex_lem A hU.aux_sym_5639 hyR h_step_17833.1 (ht 1) hdom
    have h_step_34892 : U.aux_sym_7037 ((e : ℝ) • aux_sym_18 (aux_sym_7939.aux_sym_317 y) - U.α) :=
      of_subalgebra_complex_lem_6 U A.auxDef_261 y hU.proj (hU.aux_sym_11016 s (ht 1)) hU.aux_sym_645.2.nonempty
        (fun φ => aux_lem_253 φ (ht 1) (ht 2) hs) (aux_le_lem_7200 hy1) hC
    obtain ⟨h, hh, aux_sym_8036⟩ := h_step_54589 (n + 1) d e (aux_sym_7939 R) U (aux_sym_7939.aux_sym_317 y) (A.aux_sym_257 U c) aux_sym_5053 hU.aux_sym_645 h_step_36678.1 hindep h_step_53066
      hpos h_step_34892 j
    have hcast : ((j + (n + 1) + 3 : ℕ) : ℝ) = (j : ℝ) + ((n + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
    obtain ⟨f, hf, aux_sym_4336⟩ := aux_sym_9179 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_step_17833 hU (j + (n + 1) + 3) j
      ⟨h, by rw [hcast]; exact hh, aux_sym_8036⟩
    obtain ⟨cc, hcc, hlv⟩ := ((h_step_10585 k K (n + 1)).2 A.D).2.2 D
    refine ⟨f * cc ^ (j + (n + 1) + 3), mul_ne_zero hf (pow_ne_zero _ hcc), fun O hO => ?_⟩
    obtain ⟨aux_sym_3389, aux_sym_989⟩ := hc.1 O hO
    obtain ⟨u, hu1, hu2⟩ := h_step_42902 k K (n + 1) d y (A.ring aux_sym_3389 : Set K) (A.z aux_sym_3389) (A.a aux_sym_3389) A.D O hy0 (A.aux_sym_7565 aux_sym_3389).2
      (fun x hx => aux_sym_989 x hx)
    refine ⟨u, hu1, fun a => ?_⟩
    have aux_sym_6589 : O.valuation (A.auxDef_8304 aux_sym_3389) = O.valuation (auxDef_13294 A.D u) := hu2.symm
    calc O.valuation (y a ^ j * (f * cc ^ (j + (n + 1) + 3)))
        = O.valuation (y a ^ j * f) * O.valuation cc ^ (j + (n + 1) + 3) := by rw [← mul_assoc, map_mul, map_pow]
      _ ≤ O.valuation (A.auxDef_8304 aux_sym_3389) ^ (j + (n + 1) + 3) * O.valuation cc ^ (j + (n + 1) + 3) :=
        mul_le_mul_left (aux_sym_4336 O aux_sym_3389 aux_sym_989 a) _
      _ = O.valuation (auxDef_13294 D u) ^ (j + (n + 1) + 3) := by rw [hlv u, aux_sym_6589, map_mul, mul_pow, mul_comm]

end aux_sym_5167.aux_sym_7962.AuxNs2938
