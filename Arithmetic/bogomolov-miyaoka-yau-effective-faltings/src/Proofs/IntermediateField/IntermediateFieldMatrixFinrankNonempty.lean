import Proofs.General.AuxLemmas941

noncomputable section

open Set aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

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

private def aux_decl_591 {d n : ℕ} {y : Fin d → K} (A : AuxStruct20 k y n) (t : K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ Unit → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.aux_sym_10069 b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.aux_sym_10069 b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => t

private theorem mem_of_subalgebra_lem_25 {d n : ℕ} {y : Fin d → K} (A : AuxStruct20 k y n) (t : K) (R : Subalgebra k K)
    (h : ∀ i, aux_decl_591 A t i ∈ R) : A.AuxNs1035 R ∧ t ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    h (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))⟩

private theorem aux_le_lem_4211 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {Y Y' V W L f s c : Γ} {e e' q : ℕ}
    (hY : 1 ≤ Y) (hq : e' ≤ q) (aux_sym_4336 : Y ^ (e * q) * f ≤ L ^ (e * q) * W ^ e) (hdom : s * W ≤ Y' ^ e')
    (hY' : Y' ≤ Y) (hV : V ≤ Y) : V ^ (e * (q - e')) * (f * s ^ e * c ^ (e * q)) ≤ (c * L) ^ (e * q) := by
  have h_step_33655 : Y ^ (e * e') ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hY))
  have hsplit : Y ^ (e * q) = Y ^ (e * (q - e')) * Y ^ (e * e') := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hq]
  have h1 : Y ^ (e * (q - e')) * (f * s ^ e) * Y ^ (e * e') ≤ L ^ (e * q) * Y ^ (e * e') := by
    calc Y ^ (e * (q - e')) * (f * s ^ e) * Y ^ (e * e') = Y ^ (e * q) * f * s ^ e := by
          rw [hsplit]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ L ^ (e * q) * W ^ e * s ^ e := mul_le_mul_left aux_sym_4336 _
      _ = L ^ (e * q) * (s * W) ^ e := by rw [mul_pow, mul_assoc, mul_comm (W ^ e)]
      _ ≤ L ^ (e * q) * (Y ^ e') ^ e := mul_le_mul_right (pow_le_pow_left' (hdom.trans (pow_le_pow_left' hY' _)) _) _
      _ = L ^ (e * q) * Y ^ (e * e') := by rw [← pow_mul, mul_comm e' e]
  have h2 : Y ^ (e * (q - e')) * (f * s ^ e) ≤ L ^ (e * q) := by
    simpa only [mul_inv_cancel_right₀ h_step_33655] using mul_le_mul_left h1 (Y ^ (e * e'))⁻¹
  calc V ^ (e * (q - e')) * (f * s ^ e * c ^ (e * q)) ≤ Y ^ (e * (q - e')) * (f * s ^ e) * c ^ (e * q) := by
        rw [← mul_assoc]; exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hV _) _) _
    _ ≤ L ^ (e * q) * c ^ (e * q) := mul_le_mul_left h2 _
    _ = (c * L) ^ (e * q) := by rw [mul_pow, mul_comm]

private theorem aux_le_lem_7275 (ε : ℝ) (hε : 0 < ε) (e e' : ℕ) :
    (1 - ε) * ((e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1) : ℕ) : ℝ) ≤ ((e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1 - e')) : ℕ) := by
  have hle : e' ≤ e' * (⌈ε⁻¹⌉₊ + 1) + 1 := by nlinarith
  have hceil : 1 ≤ ε * ⌈ε⁻¹⌉₊ := by
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
      _ ≤ ε * ⌈ε⁻¹⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hε.le
  push_cast [Nat.cast_sub hle]
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have aux_sym_7719 : (0 : ℝ) ≤ e' := Nat.cast_nonneg e'
  nlinarith [mul_nonneg he aux_sym_7719, mul_nonneg (mul_nonneg he aux_sym_7719) (sub_nonneg.2 hceil), mul_nonneg he hε.le]

theorem aux_lem_24391 : auxDef_1172 := by
  intro h_step_10585 h_step_42853 h_step_41075 aux_sym_9862 h_step_42902 h_step_5197 h_step_38097 h_step_14012 h_step_9855 aux_sym_9179 h_step_51528 hPos k K _ _ _ _ n d D y hinj hy0 hy1 hfin ε hε
  have : CharZero k := (algebraMap k ℂ).charZero
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨b, hb⟩ := ((h_step_10585 k K n).2 D).1 (d + 2) y halg
  cases n with
  | zero =>
    have hk : Algebra.IsAlgebraic k K := hb.isEmpty_iff_isAlgebraic.mp inferInstance
    refine ⟨1, 1, 1, one_pos, by push_cast; linarith, one_ne_zero, fun O hO => ⟨Fin.elim0, fun _ i => i.elim0,
      fun a => ?_⟩⟩
    have hy : y a ∈ O := aux_sym_10156 O hO (hk.isAlgebraic (y a)).isIntegral
    simpa [auxDef_13294, Matrix.det_isEmpty] using O.valuation_le_one ⟨y a, hy⟩
  | succ n =>
    have aux_sym_6778 : HasTrdeg2 k K (n + 1) := ⟨_, hb⟩
    have h_step_6774 : Nonempty (AuxNs400 k K) := aux_nonempty_lem_40 y
    obtain ⟨A⟩ := h_step_42853 k K (n + 1) d y h_step_6774 aux_sym_6778 hinj hy0 hy1
    obtain ⟨aux_sym_5053, h_step_11398⟩ := ((h_step_10585 k K (n + 1)).2 A.D).1 (d + 2) y halg
    have h_step_4656 : aux_sym_211 A.D (y ∘ aux_sym_5053) ≠ 0 := (((h_step_10585 k K (n + 1)).2 A.D).2.1 aux_sym_6778 _).1 h_step_11398
    obtain ⟨c, hc⟩ := h_step_41075 k K (n + 1) (d + 2) y A hinj
    obtain ⟨R, U, hU, hu⟩ := h_step_5197 k K _ (n + 1) A.auxDef_261 A.D (aux_decl_591 A (aux_sym_211 A.D (y ∘ aux_sym_5053))⁻¹) h_step_6774 A.basis A.dual
    obtain ⟨h_step_17833, ht⟩ := mem_of_subalgebra_lem_25 A _ R hu
    have h_step_36678 := h_step_9855 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_step_17833 hU
    obtain ⟨N, aux_sym_1749, T, hcov, hdisc⟩ := h_step_14012 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_step_17833 hU
    have h_step_53066 := h_step_51528 (n + 1) d N c (aux_sym_7939 R) U (aux_sym_7939.aux_sym_317 y) (A.aux_sym_257 U c) T _ _ hU.aux_sym_645 h_step_36678.1
      (h_step_36678.2 N aux_sym_1749 T hcov hdisc)
    have hindep := (h_step_38097 k K (n + 1) R U A.auxDef_261 (y ∘ aux_sym_5053) A.D hU (fun i => (h_step_17833.2.1 _).1) h_step_4656 ht).1
    obtain ⟨s, e', hs, hdom⟩ := aux_sym_9862 k K d (n + 1 + 1) y (A.w ∘ A.o) hy1 halg
    have aux_sym_2439 : 0 < e' * (⌈ε⁻¹⌉₊ + 1) + 1 := Nat.succ_pos _
    have h_step_12378 : e' ≤ e' * (⌈ε⁻¹⌉₊ + 1) + 1 := by nlinarith
    have h_step_20461 := hPos n d (aux_sym_7939 R) U (aux_sym_7939.aux_sym_317 y) (A.aux_sym_257 U c) aux_sym_5053 hU.aux_sym_645 hU.aux_sym_9227.isOpen h_step_36678.1 hindep
      h_step_53066 ((e' * (⌈ε⁻¹⌉₊ + 1) + 1 : ℕ) : ℝ)⁻¹ (by positivity)
    obtain ⟨e, f, he, hf, aux_sym_4336⟩ := aux_sym_9179 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_step_17833 hU _ aux_sym_2439 h_step_20461
    obtain ⟨cc, hcc, hlv⟩ := ((h_step_10585 k K (n + 1)).2 A.D).2.2 D
    refine ⟨e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1), e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1 - e'),
      f * s ^ e * cc ^ (e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1)), Nat.mul_pos he aux_sym_2439, aux_le_lem_7275 ε hε e e',
      mul_ne_zero (mul_ne_zero hf (pow_ne_zero _ hs)) (pow_ne_zero _ hcc), fun O hO => ?_⟩
    obtain ⟨aux_sym_3389, aux_sym_989⟩ := hc.1 O hO
    obtain ⟨u, hu1, hu2⟩ := h_step_42902 k K (n + 1) d y (A.ring aux_sym_3389 : Set K) (A.z aux_sym_3389) (A.a aux_sym_3389) A.D O hy0 (A.aux_sym_7565 aux_sym_3389).2
      (fun x hx => aux_sym_989 x hx)
    refine ⟨u, hu1, fun a => ?_⟩
    obtain ⟨h_step_51187, -, hamax⟩ := Finset.exists_max_image Finset.univ (fun a => O.valuation (y a)) Finset.univ_nonempty
    obtain ⟨i, hi⟩ := aux_sym_4336 O aux_sym_3389 aux_sym_989 h_step_51187
    obtain ⟨a', ha'⟩ := hdom i O hO
    have hY : 1 ≤ O.valuation (y h_step_51187) := by simpa [hy1] using hamax 1 (Finset.mem_univ _)
    rw [hlv u, map_mul, map_pow, map_mul, map_mul, map_pow, map_pow, map_mul]
    simp only [map_mul, map_pow] at hi ha'
    exact aux_le_lem_4211 hY h_step_12378 (by rw [hu2]; exact hi) ha' (hamax a' (Finset.mem_univ _)) (hamax a (Finset.mem_univ _))

end aux_sym_5167.aux_sym_7962.aux_sym_279
