module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Galois.GaloisNumberFieldSubmoduleEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs1279.AuxNs863

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem finset_card_le_lem_50 (u s a l : ℝ) (hs : 0 < s) (K : ℕ) :
    ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).card ≤ ⌈l / s⌉₊ := by
  classical
  rcases ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).eq_empty_or_nonempty
    with h | h
  · rw [h]; simp
  · have hi₀ := Finset.min'_mem _ h
    have hsub : (Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l) ⊆
        Finset.Ico (Finset.min' _ h) (Finset.min' _ h + ⌈l / s⌉₊) := by
      intro i hi
      have h1 := Finset.min'_le _ i hi
      have hi' := (Finset.mem_filter.1 hi).2
      have h_step_51736 := (Finset.mem_filter.1 hi₀).2
      rw [Finset.mem_Ico]
      refine ⟨h1, ?_⟩
      have he : ((i : ℝ) - (Finset.min' _ h : ℕ)) * s = (u + i * s) - (u + (Finset.min' _ h : ℕ) * s) := by ring
      have h2 : ((i : ℝ) - (Finset.min' _ h : ℕ)) * s < l := by rw [he]; linarith [hi'.2, h_step_51736.1]
      have h3 : (i : ℝ) - (Finset.min' _ h : ℕ) < l / s := by rw [lt_div_iff₀ hs]; linarith
      have h4 : (i : ℝ) < (Finset.min' _ h : ℕ) + (⌈l / s⌉₊ : ℕ) := by linarith [Nat.le_ceil (l / s)]
      exact_mod_cast h4
    calc _ ≤ (Finset.Ico (Finset.min' _ h) (Finset.min' _ h + ⌈l / s⌉₊)).card := Finset.card_le_card hsub
      _ = ⌈l / s⌉₊ := by simp

theorem finset_sum_le_lem_74 (u s a l M : ℝ) (hs : 0 < s) (K : ℕ) (f : ℕ → ℝ) (hM : 0 ≤ M)
    (hf : ∀ i, f i ≤ M) (hz : ∀ i : ℕ, ¬ (a ≤ u + i * s ∧ u + i * s < a + l) → f i = 0) :
    ∑ i ∈ Finset.range K, f i ≤ ⌈l / s⌉₊ * M := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)
    (fun i _ hi => by by_contra h; exact hi (hz i h))]
  calc _ ≤ ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).card • M :=
        Finset.sum_le_card_nsmul _ _ _ (fun i _ => hf i)
    _ ≤ ⌈l / s⌉₊ * M := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast finset_card_le_lem_50 u s a l hs K) hM

theorem sum_le_of_finset_lem_5 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hle : ∀ i ∈ s, f i ≤ M) (aux_sym_3753 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → f j = 0) : ∑ i ∈ s, f i ≤ M := by
  classical
  by_cases aux_sym_3246 : ∀ i ∈ s, f i = 0
  · rw [Finset.sum_eq_zero aux_sym_3246]; exact hM
  · push_neg at aux_sym_3246
    obtain ⟨i, hi, aux_sym_8036⟩ := aux_sym_3246
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => aux_sym_3753 i hi j hj (Ne.symm hji) aux_sym_8036)]
    exact hle i hi

theorem aux_lem_19964 (η : ℝ) (ψ : ℕ → ℝ) (s M₀ : ℕ) (hη : 0 < η) (hM : 0 < M₀) (v : ℝ) :
    aux_sym_7892 η ψ s v = if ((s * M₀ : ℕ) : ℤ) ≤ ⌊v / (η / M₀)⌋ then
      ψ ((⌊v / (η / M₀)⌋.toNat - s * M₀) / M₀) else 0 := by
  have hM' : (0 : ℝ) < M₀ := by exact_mod_cast hM
  have h_step_45439 : v / (η / M₀) = v * M₀ / η := by field_simp
  unfold aux_sym_7892
  have hiff : (s : ℝ) * η ≤ v ↔ ((s * M₀ : ℕ) : ℤ) ≤ ⌊v / (η / M₀)⌋ := by
    rw [Int.le_floor, h_step_45439, le_div_iff₀ hη]; push_cast
    constructor <;> intro h <;> nlinarith
  by_cases h : (s : ℝ) * η ≤ v
  · rw [if_pos h, if_pos (hiff.1 h)]
    congr 1
    have h1 : (v - s * η) / η = (v / (η / M₀) - ((s * M₀ : ℕ) : ℝ)) / (M₀ : ℝ) := by
      push_cast; field_simp
    rw [h1, Nat.floor_div_natCast, ← Int.floor_toNat, Int.floor_sub_natCast]
    congr 1
    generalize s * M₀ = k
    omega
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

theorem aux_lem_28418 (η : ℝ) (ψ : ℕ → ℝ) (s M₀ : ℕ) (hη : 0 < η) (hM : 0 < M₀) :
    auxDef_6286 (η / M₀) (aux_sym_7892 η ψ s) := by
  intro u
  have he : 0 < η / M₀ := div_pos hη (by exact_mod_cast hM)
  rw [aux_lem_19964 η ψ s M₀ hη hM u, aux_lem_19964 η ψ s M₀ hη hM, mul_div_cancel_left₀ _ he.ne',
    Int.floor_intCast]

theorem aux_ne_zero_lem_32 (η β₀ : ℝ) (ψ : ℕ → ℝ) (s : ℕ) (hη : 0 < η)
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) (u : ℝ) (h : aux_sym_7892 η ψ s u ≠ 0) :
    (s : ℝ) * η ≤ u ∧ u < s * η + β₀ ∧ ∃ j, ψ j ≠ 0 := by
  unfold aux_sym_7892 at h
  split_ifs at h with hs
  swap
  · exact absurd rfl h
  refine ⟨hs, ?_, ⟨_, h⟩⟩
  have h1 : ¬ β₀ < ((⌊(u - s * η) / η⌋₊ : ℕ) + 1) * η := fun h' => h (hz _ h')
  have h2 := Nat.lt_floor_add_one ((u - s * η) / η)
  rw [div_lt_iff₀ hη] at h2
  push_neg at h1
  linarith

section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {β₀ A a : ℝ} {c : ℕ} {B : ℝ}

theorem le_of_alg_hom_lem_42 (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (b : Fin AuxStruct101.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) : 0 ≤ AuxStruct101.aux_sym_7528 b τ u := by
  unfold aux_sym_2318.aux_sym_7528 aux_sym_8317
  refine Finset.sum_nonneg fun ν _ => ?_
  unfold aux_sym_7892; split_ifs <;> positivity

theorem eq_zero_of_alg_hom_log_lem (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (hη : 0 < AuxStruct101.η) (b : Fin AuxStruct101.I) (τ : L ≃ₐ[ℚ] L) {u : ℝ}
    (hu : u < 0 ∨ Real.log AuxStruct101.x ≤ u) : AuxStruct101.aux_sym_7528 b τ u = 0 := by
  unfold aux_sym_2318.aux_sym_7528 aux_sym_8317
  refine Finset.sum_eq_zero fun ν _ => ?_
  by_contra h
  obtain ⟨h1, h2, -⟩ := aux_ne_zero_lem_32 AuxStruct101.η β₀ _ _ hη (fun j hj => by simp [AuxStruct101.ψ_zero ν τ j hj]) u h
  have h3 := AuxStruct101.aux_sym_10469 ν
  have h4 : (0 : ℝ) ≤ (AuxStruct101.start ν : ℝ) * AuxStruct101.η := by positivity
  rcases hu with hu | hu <;> linarith

theorem le_of_alg_hom_lem_63 (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (hη : 0 < AuxStruct101.η) (hx : 0 ≤ AuxStruct101.x) (b : Fin AuxStruct101.I) (τ : L ≃ₐ[ℚ] L)
    (u : ℝ) : AuxStruct101.aux_sym_7528 b τ u ≤ AuxStruct101.x := by
  unfold aux_sym_2318.aux_sym_7528 aux_sym_8317
  refine sum_le_of_finset_lem_5 _ _ _ hx (fun ν _ => ?_) (fun ν hν ν' hν' aux_sym_8036 h0 => ?_)
  · unfold aux_sym_7892; split_ifs
    · exact le_trans (Nat.cast_le.2 (AuxStruct101.fld_838 ν τ _)) (AuxStruct101.num_le ν)
    · exact hx
  · by_contra h1
    obtain ⟨a1, a2, a3⟩ := aux_ne_zero_lem_32 AuxStruct101.η β₀ _ _ hη (fun j hj => by simp [AuxStruct101.ψ_zero ν τ j hj]) u h0
    obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_ne_zero_lem_32 AuxStruct101.η β₀ _ _ hη (fun j hj => by simp [AuxStruct101.ψ_zero ν' τ j hj]) u h1
    have hb : AuxStruct101.aux_sym_7739 ν = AuxStruct101.aux_sym_7739 ν' := by rw [(Finset.mem_filter.1 hν).2, (Finset.mem_filter.1 hν').2]
    obtain ⟨j, hj⟩ := a3
    obtain ⟨j', hj'⟩ := aux_sym_5404
    rcases AuxStruct101.aux_sym_6434 ν ν' aux_sym_8036 hb τ ⟨j, fun h => hj (by simp [h])⟩ ⟨j', fun h => hj' (by simp [h])⟩ with h | h <;>
      linarith

theorem of_alg_hom_lem_26 (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (hη : 0 < AuxStruct101.η) (M₀ : ℕ) (hM : 0 < M₀) (b : Fin AuxStruct101.I)
    (τ : L ≃ₐ[ℚ] L) : auxDef_6286 (AuxStruct101.η / M₀) (AuxStruct101.aux_sym_7528 b τ) := by
  intro u
  unfold aux_sym_2318.aux_sym_7528 aux_sym_8317
  exact Finset.sum_congr rfl fun ν _ => aux_lem_28418 AuxStruct101.η _ _ M₀ hη hM u

theorem sum_eq_of_alg_hom_lem_7 {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105)
    (hη : 0 < R.aux_sym_3124) (h_step_21851 : R.aux_sym_3124 ≤ 1 / 10) (hL : 0 ≤ R.auxDef_5804) (b : Fin AuxStruct101.I) (τ : L ≃ₐ[ℚ] L) (v : ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k => R.auxDef_8728 k = b), R.S k τ v =
      AuxStruct101.aux_sym_7528 b τ v + aux_sym_287 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b) τ v := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · unfold aux_sym_2318.aux_sym_7528 aux_sym_8317
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : AuxStruct101.aux_sym_7739 ν = b <;> simp [h, AuxNs3715.auxDef_8728, AuxNs3715.S]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun j _ => by simp [AuxNs3715.auxDef_8728, hb'])
      (by simp)]
    simp only [AuxNs3715.auxDef_8728, AuxNs3715.S, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun i => aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b) i τ v) R.aux_decl_444]
    exact finset_sum_eq_lem_131 hη h_step_21851 hL τ v

end Block

section AuxNs1625

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {β₀ A a : ℝ} {c : ℕ} {B : ℝ}
  {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B}

theorem of_card_lem_73 {X : Type*} (S T : X → Prop)
    (h : (Nat.card {x // S x ∧ T x} : ℝ) / Nat.card {x // S x} = 1) (x : X) (hx : S x) : T x := by
  have hden : Nat.card {x // S x} ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  have heq : Nat.card {x // S x ∧ T x} = Nat.card {x // S x} := by
    have h1 := (div_eq_one_iff_eq (by exact_mod_cast hden)).1 h
    exact_mod_cast h1
  haveI : Finite {x // S x} := Nat.finite_of_card_ne_zero hden
  have hinj : Function.Injective (fun y : {x // S x ∧ T x} => (⟨y.1, y.2.1⟩ : {x // S x})) :=
    fun y z hyz => Subtype.ext (congrArg (fun w : {x // S x} => w.1) hyz)
  obtain ⟨y, hy⟩ := (hinj.bijective_of_nat_card_le heq.ge).2 ⟨x, hx⟩
  have : y.1 = x := congrArg Subtype.val hy
  exact this ▸ y.2.2

theorem aux_eq_lem_8874 (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) (p : R.supp) (hp : (p.1.1.P : ℕ) = R.q₀) :
    (R.L' p).aux_sym_2504 = 1 := by
  have : Fact ((p.1.1.P : ℕ)).Prime := ⟨p.1.1.P.2⟩
  have hs := R.fld_364
  rw [← hp] at hs
  unfold idealAlgHomPrimeDef at hs
  split_ifs at hs with hc
  swap
  · norm_num at hs
  have aux_sym_5181 := ideal_ring_hom_of_zmod_lem (p.1.1.P : ℕ) p.1.1.ι
  have h_step_19934 := of_card_lem_73 _ _ hs (RingHom.ker p.1.1.ι) ⟨aux_sym_5181.1.isPrime, aux_sym_5181.2⟩
  have h1 := (ring_hom_iff_of_zmod_lem (p.1.1.P : ℕ) p.1.1.ι 1).2 h_step_19934
  obtain ⟨σ, -, huniq⟩ := eq_of_galois_ring_hom_lem (L := L) (p.1.1.P : ℕ) hc.2 p.1.1.ι
  rw [huniq _ (R.L' p).frob, huniq 1 h1]

theorem log_finset_le_of_alg_hom_lem (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105)
    (hx : Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))) ≤ AuxStruct101.x)
    (p : R.supp) (b : Fin AuxStruct101.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ i ∈ Finset.range ((R.L' p).aux_sym_7328 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.auxDef_8728 k = b),
      R.S k ((R.L' p).aux_sym_2504 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (AuxStruct101.aux_sym_3042 : ℝ) / 2 := by
  set E' := (|a| + 12) * (cH : ℝ) + 10 * (|a| + 8) with h_step_42058
  have h_step_814 : 0 ≤ E' := by positivity
  have hx1 : 1 ≤ AuxStruct101.x := le_trans (Real.one_le_exp (by positivity)) hx
  have hx0 : 0 < AuxStruct101.x := by linarith
  have ht : 12 + 4 * E' ≤ Real.log AuxStruct101.x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hη : 0 < AuxStruct101.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) AuxStruct101.fld_2507
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.fld_972
  have h_step_20624 : 0 < R.aux_sym_3124 := div_pos hη (by linarith)
  have h_step_15280 : R.aux_sym_3124 ≤ 1 / 10 := by
    have : R.aux_sym_3124 ≤ AuxStruct101.η := div_le_self hη.le hM
    linarith [AuxStruct101.fld_1681]
  have hq₀ : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.two_le
  have h_step_45126 : 0 ≤ R.auxDef_5804 := Real.log_nonneg (by linarith)
  have h_step_25930 : (5 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast (R.pl p.1 p.2).aux_sym_10850
  have h_step_20083 : 1 < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  set s := Real.log ((R.L' p).P : ℝ) with hs
  have hs1 : 1 < s := lt_of_lt_of_le h_step_20083 (Real.log_le_log (by norm_num) h_step_25930)
  have hs0 : 0 < s := by linarith
  rw [Finset.sum_congr rfl (fun i _ => sum_eq_of_alg_hom_lem_7 R h_step_20624 h_step_15280 h_step_45126 b _ _), Finset.sum_add_distrib]
  have hA := finset_sum_le_lem_74 u s 0 (Real.log AuxStruct101.x) AuxStruct101.x hs0 ((R.L' p).aux_sym_7328 + 1)
    (fun i => AuxStruct101.aux_sym_7528 b ((R.L' p).aux_sym_2504 ^ i * τ) (u + i * s)) hx0.le
    (fun i => le_of_alg_hom_lem_63 AuxStruct101 hη hx0.le b _ _)
    (fun i hi => eq_zero_of_alg_hom_log_lem AuxStruct101 hη b _ (by
      by_contra h; push_neg at h; exact hi ⟨by linarith [h.1], by linarith [h.2]⟩))
  have hB := finset_sum_le_lem_74 u s R.auxDef_5804 R.auxDef_5804 (AuxStruct101.sc.n : ℝ) hs0 ((R.L' p).aux_sym_7328 + 1)
    (fun i => aux_sym_287 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b) ((R.L' p).aux_sym_2504 ^ i * τ) (u + i * s)) (by positivity)
    (fun i => aux_le_lem_3155 (fun τ u => le_of_alg_hom_lem_42 AuxStruct101 b τ u) _ _)
    (fun i hi => aux_eq_zero_lem_1550 h_step_20624 _ (by
      by_contra h; push_neg at h; exact hi ⟨h.1, by linarith [h.2]⟩))
  have hceil : ∀ l : ℝ, 0 ≤ l → (⌈l / s⌉₊ : ℝ) ≤ l + 1 := fun l hl => by
    have h1 := (Nat.ceil_lt_add_one (div_nonneg hl hs0.le)).le
    have h2 : l / s ≤ l := div_le_self hl hs1.le
    linarith
  have h_step_22039 : R.auxDef_5804 ≤ 1 + E' * Real.log AuxStruct101.x := by
    unfold AuxNs3715.auxDef_5804
    have h1 := R.fld_2985
    have hE : (a + 12) * cH + 10 * (a + 8) ≤ E' := by
      have : a ≤ |a| := le_abs_self a
      have : (0 : ℝ) ≤ cH := Nat.cast_nonneg _
      nlinarith
    have h2 : AuxStruct101.x ^ ((a + 12) * cH + 10 * (a + 8)) ≤ AuxStruct101.x ^ E' := Real.rpow_le_rpow_of_exponent_le hx1 hE
    have h3 : Real.log R.q₀ ≤ Real.log (2 * AuxStruct101.x ^ E') := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0] at h3
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hn : (AuxStruct101.sc.n : ℝ) ≤ AuxStruct101.x + 1 := by rw [AuxStruct101.aux_sym_4392.n_eq]; exact (Nat.ceil_lt_add_one hx0.le).le
  have aux_sym_1930 : (0 : ℝ) ≤ AuxStruct101.sc.n := Nat.cast_nonneg _
  have hm : AuxStruct101.x * Real.log AuxStruct101.x ^ 2 ≤ (AuxStruct101.aux_sym_3042 : ℝ) := Nat.le_ceil _
  have h_step_54585 := hceil (Real.log AuxStruct101.x) (by linarith)
  have h_step_30259 := hceil R.auxDef_5804 h_step_45126
  have aux_sym_9449 : 0 ≤ Real.log AuxStruct101.x := by linarith
  have key : Real.log AuxStruct101.x + 1 + 2 * (2 + E' * Real.log AuxStruct101.x) ≤ Real.log AuxStruct101.x ^ 2 / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht) aux_sym_9449, mul_nonneg h_step_814 aux_sym_9449]
  calc _ ≤ (⌈Real.log AuxStruct101.x / s⌉₊ : ℝ) * AuxStruct101.x + ⌈R.auxDef_5804 / s⌉₊ * (AuxStruct101.sc.n : ℝ) := by
        simpa using add_le_add hA hB
    _ ≤ (Real.log AuxStruct101.x + 1) * AuxStruct101.x + (2 + E' * Real.log AuxStruct101.x) * (2 * AuxStruct101.x) := by
        refine add_le_add (mul_le_mul_of_nonneg_right h_step_54585 hx0.le) ?_
        exact mul_le_mul (by linarith) (by linarith) aux_sym_1930 (by positivity)
    _ ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left key hx0.le]
    _ ≤ _ := by linarith

theorem log_finset_le_of_alg_hom_lem_2 (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105)
    (hx : Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))) ≤ AuxStruct101.x)
    (p : R.supp) (hp : (p.1.1.P : ℕ) = R.q₀) (b : Fin AuxStruct101.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ i ∈ Finset.range ((R.L' p).aux_sym_7328 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.auxDef_8728 k = b),
      R.S k ((R.L' p).aux_sym_2504 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ AuxStruct101.sc.n := by
  have hx1 : 1 ≤ AuxStruct101.x := le_trans (Real.one_le_exp (by positivity)) hx
  have hx0 : 0 < AuxStruct101.x := by linarith
  have hη : 0 < AuxStruct101.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) AuxStruct101.fld_2507
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.fld_972
  have h_step_20624 : 0 < R.aux_sym_3124 := div_pos hη (by linarith)
  have h_step_15280 : R.aux_sym_3124 ≤ 1 / 10 := by
    have : R.aux_sym_3124 ≤ AuxStruct101.η := div_le_self hη.le hM
    linarith [AuxStruct101.fld_1681]
  have hq₀ : (1 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_3.one_lt
  have h_step_45126 : 0 ≤ R.auxDef_5804 := Real.log_nonneg hq₀.le
  have h_step_25146 : 0 < R.auxDef_5804 := Real.log_pos hq₀
  have hxq : AuxStruct101.x ≤ R.q₀ := by
    have ha := R.fld_404
    have hE : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ cH := Nat.cast_nonneg _
      nlinarith
    have h2 := Real.rpow_le_rpow_of_exponent_le hx1 hE
    rw [Real.rpow_one] at h2
    exact h2.trans R.fld_986
  have h_step_51966 : Real.log AuxStruct101.x ≤ R.auxDef_5804 := Real.log_le_log hx0 hxq
  have hxn : AuxStruct101.x ≤ AuxStruct101.sc.n := by rw [AuxStruct101.aux_sym_4392.n_eq]; exact Nat.le_ceil _
  have hFn : ∀ τ u, AuxStruct101.aux_sym_7528 b τ u ≤ AuxStruct101.sc.n := fun τ u => (le_of_alg_hom_lem_63 AuxStruct101 hη hx0.le b τ u).trans hxn
  have h_step_34781 := aux_eq_lem_8874 R p hp
  have hPL : Real.log ((R.L' p).P : ℝ) = R.auxDef_5804 := by
    rw [show (R.L' p).P = R.q₀ from hp]; rfl
  rw [h_step_34781, hPL]
  simp only [one_pow, one_mul]
  rw [Finset.sum_congr rfl (fun i _ => sum_eq_of_alg_hom_lem_7 R h_step_20624 h_step_15280 h_step_45126 b _ _), Finset.sum_add_distrib]
  have hg := finset_sum_le_lem_74 (u - R.auxDef_5804) R.auxDef_5804 0 R.auxDef_5804 (AuxStruct101.sc.n : ℝ) h_step_25146 ((R.L' p).aux_sym_7328 + 2)
    (fun i => AuxStruct101.aux_sym_7528 b τ (u - R.auxDef_5804 + i * R.auxDef_5804) +
      aux_sym_287 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b) τ (u - R.auxDef_5804 + i * R.auxDef_5804 + R.auxDef_5804)) (by positivity)
    (fun i => aux_le_lem_5305 h_step_20624 hFn (fun τ => of_alg_hom_lem_26 AuxStruct101 hη R.M₀ R.fld_972 b τ) τ _)
    (fun i hi => by
      have h1 : AuxStruct101.aux_sym_7528 b τ (u - R.auxDef_5804 + i * R.auxDef_5804) = 0 := eq_zero_of_alg_hom_log_lem AuxStruct101 hη b τ (by
        by_contra h; push_neg at h; exact hi ⟨h.1, by linarith [h.2]⟩)
      have h2 : aux_sym_287 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b) τ (u - R.auxDef_5804 + i * R.auxDef_5804 + R.auxDef_5804) = 0 :=
        aux_eq_zero_lem_1550 h_step_20624 τ (by
          by_contra h; push_neg at h; exact hi ⟨by linarith [h.1], by linarith [h.2]⟩)
      simp only [h1, h2, add_zero])
  rw [div_self h_step_25146.ne', Nat.ceil_one, Nat.cast_one, one_mul, Finset.sum_add_distrib] at hg
  have hA : ∑ i ∈ Finset.range ((R.L' p).aux_sym_7328 + 1), AuxStruct101.aux_sym_7528 b τ (u + i * R.auxDef_5804) ≤
      ∑ i ∈ Finset.range ((R.L' p).aux_sym_7328 + 2), AuxStruct101.aux_sym_7528 b τ (u - R.auxDef_5804 + i * R.auxDef_5804) := by
    rw [Finset.sum_range_succ' (fun i : ℕ => AuxStruct101.aux_sym_7528 b τ (u - R.auxDef_5804 + i * R.auxDef_5804))]
    have e : ∀ i : ℕ, u - R.auxDef_5804 + ((i + 1 : ℕ) : ℝ) * R.auxDef_5804 = u + i * R.auxDef_5804 := fun i => by push_cast; ring
    simp only [e]
    linarith [le_of_alg_hom_lem_42 AuxStruct101 b τ (u - R.auxDef_5804 + ((0 : ℕ) : ℝ) * R.auxDef_5804)]
  have hB : ∑ i ∈ Finset.range ((R.L' p).aux_sym_7328 + 1), aux_sym_287 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b) τ (u + i * R.auxDef_5804) ≤
      ∑ i ∈ Finset.range ((R.L' p).aux_sym_7328 + 2),
        aux_sym_287 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b) τ (u - R.auxDef_5804 + i * R.auxDef_5804 + R.auxDef_5804) := by
    rw [Finset.sum_range_succ _ ((R.L' p).aux_sym_7328 + 1)]
    have e : ∀ i : ℕ, u - R.auxDef_5804 + (i : ℝ) * R.auxDef_5804 + R.auxDef_5804 = u + i * R.auxDef_5804 := fun i => by ring
    simp only [e]
    linarith [aux_le_lem_9118 (η' := R.aux_sym_3124) (L := R.auxDef_5804) hFn τ (u + (((R.L' p).aux_sym_7328 + 1 : ℕ) : ℝ) * R.auxDef_5804)]
  linarith

end AuxNs1625

end aux_sym_10207.AuxNs1279.AuxNs863
