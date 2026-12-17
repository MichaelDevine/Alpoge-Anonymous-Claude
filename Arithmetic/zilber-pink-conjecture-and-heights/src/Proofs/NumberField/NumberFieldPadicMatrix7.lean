import Mathlib
import Proofs.Galois.GaloisNumberFieldMatrix41

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix Complex NumberField aux_sym_6671.aux_sym_2639
open aux_sym_7836 (AuxNs5604 aux_sym_3395)
open E (AuxStruct297 aux_sym_3254 aux_sym_274)

section h_step_17350
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem aux_lem_17986 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : aux_sym_5046 m ℚ_[l]} (hA : aux_sym_8252 a A) (hB : aux_sym_8252 b B) :
    aux_sym_8252 (a * b) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb)
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha

theorem aux_lem_25569 {a : ℝ} {A B : aux_sym_5046 m ℚ_[l]} (hA : aux_sym_8252 a A) (hB : aux_sym_8252 a B) : aux_sym_8252 a (A + B) := by
  intro i j
  rw [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i j) (hB i j))

theorem sum_mem_of_finset_lem_55 {ι : Type} (s : Finset ι) {a : ℝ} (ha : 0 ≤ a) (f : ι → aux_sym_5046 m ℚ_[l])
    (h : ∀ i ∈ s, aux_sym_8252 a (f i)) : aux_sym_8252 a (∑ i ∈ s, f i) := by
  intro j k
  rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha (fun i hi => h i hi j k)

theorem aux_lem_16779 (c : ℕ) : aux_sym_8252 1 ((c : aux_sym_5046 m ℚ_[l])) := by
  intro i j
  rw [← Matrix.diagonal_natCast, Matrix.diagonal_apply]
  split_ifs
  · simpa using Padic.norm_int_le_one (p := l) (c : ℤ)
  · simp

theorem aux_lem_20291 {A : aux_sym_5046 m ℚ_[l]} (hA : aux_sym_8252 1 A) (k : ℕ) : aux_sym_8252 1 (A ^ k) := by
  induction k with
  | zero => simpa using aux_lem_16779 (l := l) (m := m) 1
  | succ k ih => rw [pow_succ]; simpa using aux_lem_17986 zero_le_one zero_le_one ih hA

theorem aux_lem_27758 {ε δ : aux_sym_5046 m ℚ_[l]} {E : ℝ} (hE : 1 ≤ E) (hε : aux_sym_8252 E ε) (h_step_13664 : ε * ε = ε)
    (hδ : aux_sym_8252 1 δ) (hc : Commute ε δ) (N : ℕ) : aux_sym_8252 E ((ε - δ) ^ N) := by
  rw [sub_eq_add_neg, (hc.neg_right).add_pow]
  apply sum_mem_of_finset_lem_55 _ (by linarith)
  intro k _
  have h1 : aux_sym_8252 1 ((-δ) ^ (N - k)) := aux_lem_20291 (fun i j => by simpa using hδ i j) _
  have h2 : aux_sym_8252 1 ((N.choose k : aux_sym_5046 m ℚ_[l])) := aux_lem_16779 _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul]
    intro i j
    exact ((aux_lem_17986 zero_le_one zero_le_one h1 h2) i j).trans (by simpa using hE)
  · rw [IsIdempotentElem.pow_eq h_step_13664 hk.ne']
    have := aux_lem_17986 (by linarith) zero_le_one (aux_lem_17986 (by linarith) zero_le_one hε h1) h2
    simpa using this

theorem norm_le_lem_31 (c : ℚ_[l]) : ∃ (k s : ℕ), ‖c - (((k : ℚ) / (l : ℚ) ^ s : ℚ) : ℚ_[l])‖ ≤ 1 := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have h_step_17229 : (0 : ℝ) < l := by linarith
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt ‖c‖ hl
  have hz : ‖(l : ℚ_[l]) ^ s * c‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith
  set z : ℤ_[l] := ⟨_, hz⟩ with h_step_4499
  refine ⟨PadicInt.appr z s, s, ?_⟩
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ s).mpr (PadicInt.appr_spec s z)
  rw [PadicInt.norm_def] at h
  have aux_sym_2961 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have key : c - (((PadicInt.appr z s : ℚ) / (l : ℚ) ^ s : ℚ) : ℚ_[l]) =
      ((z - (PadicInt.appr z s : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) / (l : ℚ_[l]) ^ s := by
    rw [PadicInt.coe_sub, h_step_4499]
    push_cast
    field_simp
  rw [key, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  calc _ ≤ (l : ℝ) ^ (-(s : ℤ)) * (l : ℝ) ^ s := by gcongr
    _ = 1 := by rw [_root_.zpow_neg, _root_.zpow_natCast, inv_mul_cancel₀ (by positivity)]

theorem eq_of_norm_lem_11 (a : ℤ) (t e : ℕ) (h : ‖((((a : ℚ) / (l : ℚ) ^ t : ℚ)) : ℚ_[l])‖ ≤ (l : ℝ) ^ e) :
    ∃ z : ℤ, (l : ℚ) ^ e * ((a : ℚ) / (l : ℚ) ^ t) = z := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hlq : (l : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  rcases le_or_gt t e with hte | hte
  · refine ⟨a * (l : ℤ) ^ (e - t), ?_⟩
    push_cast
    rw [← Nat.sub_add_cancel hte, pow_add, Nat.add_sub_cancel]
    field_simp
  · have h2 : ‖((a : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((t - e : ℕ) : ℤ)) := by
      have hc : ((((a : ℚ) / (l : ℚ) ^ t : ℚ)) : ℚ_[l]) = (a : ℚ_[l]) / (l : ℚ_[l]) ^ t := by
        push_cast; ring
      rw [hc, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul] at h
      rw [_root_.zpow_neg, _root_.zpow_natCast]
      have ht : (l : ℝ) ^ t = (l : ℝ) ^ (t - e) * (l : ℝ) ^ e := by
        rw [← pow_add, Nat.sub_add_cancel hte.le]
      rw [ht] at h
      have hpos : (0 : ℝ) < (l : ℝ) ^ (t - e) := pow_pos hl _
      have h_step_3163 : (0 : ℝ) < (l : ℝ) ^ e := pow_pos hl _
      rw [← one_div, le_div_iff₀ hpos]
      have h' : (‖(a : ℚ_[l])‖ * (l : ℝ) ^ (t - e)) * (l : ℝ) ^ e ≤ 1 * (l : ℝ) ^ e := by
        rw [one_mul, mul_assoc]; exact h
      exact le_of_mul_le_mul_right h' h_step_3163
    obtain ⟨z, hz⟩ := (Padic.norm_int_le_pow_iff_dvd a (t - e)).mp h2
    refine ⟨z, ?_⟩
    rw [hz]
    push_cast
    rw [← Nat.sub_add_cancel hte.le, pow_add, Nat.add_sub_cancel]
    field_simp

theorem aux_eq_lem_14874 (A B : aux_sym_5046 m ℚ) : (aux_sym_274 (A * B) : aux_sym_5046 m ℚ_[l]) = aux_sym_274 A * aux_sym_274 B := by
  ext i j
  simp [aux_sym_274, Matrix.mul_apply]

theorem aux_eq_lem_330 (A B : aux_sym_5046 m ℚ) : (aux_sym_274 (A + B) : aux_sym_5046 m ℚ_[l]) = aux_sym_274 A + aux_sym_274 B := by
  ext i j
  simp [aux_sym_274]

theorem aux_eq_lem_15931 (q : ℚ) (A : aux_sym_5046 m ℚ) : (aux_sym_274 (q • A) : aux_sym_5046 m ℚ_[l]) = (q : ℚ_[l]) • aux_sym_274 A := by
  ext i j
  simp [aux_sym_274]

theorem aux_eq_lem_9288 (A : aux_sym_5046 m ℚ) (N : ℕ) : (aux_sym_274 (A ^ N) : aux_sym_5046 m ℚ_[l]) = aux_sym_274 A ^ N := by
  induction N with
  | zero => ext i j; simp [aux_sym_274, Matrix.one_apply]; split_ifs <;> simp
  | succ N ih => rw [pow_succ, aux_eq_lem_14874, ih, pow_succ]

theorem sum_eq_of_finset_lem_140 {ι : Type} (s : Finset ι) (f : ι → aux_sym_5046 m ℚ) :
    (aux_sym_274 (∑ i ∈ s, f i) : aux_sym_5046 m ℚ_[l]) = ∑ i ∈ s, aux_sym_274 (f i) := by
  ext i j
  simp [aux_sym_274, Matrix.sum_apply]

theorem aux_lem_10223 (A : aux_sym_5046 m ℤ) : aux_sym_8252 1 (aux_sym_274 (aux_sym_3395 A) : aux_sym_5046 m ℚ_[l]) := by
  intro i j
  simpa [aux_sym_274, aux_sym_3395] using Padic.norm_int_le_one (p := l) (A i j)

end h_step_17350

theorem aux_lem_6297 : numberFieldSubmoduleRingHomDef_2 := by
  intro F _ _ m ω l _ ε hO hε aux_sym_8526
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro i; exact i.elim0
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h_step_17229 : (l : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have aux_sym_2961 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have aux_sym_10652 : ∀ a ∈ aux_sym_274 (l := l) '' Set.range ω, ∀ b ∈ aux_sym_274 (l := l) '' Set.range ω, Commute a b := by
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩ _ ⟨_, ⟨g, rfl⟩, rfl⟩
    show _ * _ = _ * _
    rw [← aux_eq_lem_14874, ← aux_eq_lem_14874, ← map_mul, ← map_mul, mul_comm]
  have hcomm : ∀ a ∈ Submodule.span ℚ_[l] (aux_sym_274 (l := l) '' Set.range ω), ∀ q ∈ aux_sym_274 (l := l) '' Set.range ω,
      Commute a q := by
    intro a ha q hq
    induction ha using Submodule.span_induction with
    | mem x hx => exact aux_sym_10652 x hx q hq
    | zero => exact Commute.zero_left q
    | add x y _ _ hx hy => exact hx.add_left hy
    | smul c x _ hx => exact hx.smul_left c
  have hmul : ∀ f : F, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : F) * f) := by
    intro f
    have h1 : IsAlgebraic ℤ f :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (Algebra.IsAlgebraic.isAlgebraic f)
    obtain ⟨d, hd, hi⟩ := IsAlgebraic.exists_integral_multiple h1
    exact ⟨d, hd, by simpa [zsmul_eq_mul] using hi⟩
  obtain ⟨r, c, g, hsum⟩ := Submodule.mem_span_set'.mp hε
  have hg : ∀ i, ∃ y : F, (aux_sym_274 (ω y) : aux_sym_5046 m ℚ_[l]) = (g i : aux_sym_5046 m ℚ_[l]) := by
    intro i; obtain ⟨_, ⟨y, rfl⟩, h⟩ := (g i).2; exact ⟨y, h⟩
  choose f hf using hg
  choose d aux_sym_6653 hdi using fun i => hmul (f i)
  let b : Fin r → 𝓞 F := fun i => ⟨(d i : F) * f i, hdi i⟩
  have hbv : ∀ i, ((b i : 𝓞 F) : F) = (d i : F) * f i := fun i => rfl
  let c' : Fin r → ℚ_[l] := fun i => c i / (d i : ℚ_[l])
  have h_step_30494 : ∀ (z : ℤ) (A : aux_sym_5046 m ℚ), (aux_sym_274 ((z : aux_sym_5046 m ℚ) * A) : aux_sym_5046 m ℚ_[l]) = (z : ℚ_[l]) • aux_sym_274 A := by
    intro z A
    rw [show ((z : aux_sym_5046 m ℚ) * A) = z • A by rw [zsmul_eq_mul]]
    ext i j
    simp only [aux_sym_274, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [zsmul_eq_mul]
    push_cast
    ring
  have h_step_2989 : ∀ (z : ℕ) (A : aux_sym_5046 m ℚ), (aux_sym_274 ((z : aux_sym_5046 m ℚ) * A) : aux_sym_5046 m ℚ_[l]) = (z : ℚ_[l]) • aux_sym_274 A := by
    intro z A
    rw [show ((z : aux_sym_5046 m ℚ) * A) = z • A by rw [nsmul_eq_mul]]
    ext i j
    simp only [aux_sym_274, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [nsmul_eq_mul]
    push_cast
    ring
  have hε' : ε = ∑ i, c' i • (aux_sym_274 (ω (b i)) : aux_sym_5046 m ℚ_[l]) := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (aux_sym_274 (ω ((b i : 𝓞 F) : F)) : aux_sym_5046 m ℚ_[l]) = (d i : ℚ_[l]) • (g i : aux_sym_5046 m ℚ_[l]) := by
      rw [hbv, map_mul, map_intCast, h_step_30494, hf i]
    have hd : (d i : ℚ_[l]) ≠ 0 := by exact_mod_cast aux_sym_6653 i
    rw [h1, smul_smul]
    congr 1
    simp only [c']
    field_simp
  choose k s aux_sym_1427 using fun i => norm_le_lem_31 (l := l) (c' i)
  let q : Fin r → ℚ := fun i => (k i : ℚ) / (l : ℚ) ^ s i
  let x : F := ∑ i, (q i : F) * (b i : F)
  let S : ℕ := ∑ i, s i
  have hsle : ∀ i, s i ≤ S := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
  let y : 𝓞 F := ∑ i, ((k i * l ^ (S - s i) : ℕ) : 𝓞 F) * b i
  have hyx : ((y : 𝓞 F) : F) = ((l ^ S : ℕ) : F) * x := by
    simp only [y, x, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hS : (l : F) ^ S = (l : F) ^ (S - s i) * (l : F) ^ (s i) := by
      rw [← pow_add, Nat.sub_add_cancel (hsle i)]
    have h_step_46597 : (l : F) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
    simp only [q]
    push_cast
    rw [hS]
    field_simp
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (∑ i, ∑ j, ‖ε i j‖) aux_sym_2961
  have h_step_20276 : aux_sym_8252 ((l : ℝ) ^ e) ε := by
    intro i j
    refine le_trans ?_ he.le
    calc ‖ε i j‖ ≤ ∑ j, ‖ε i j‖ :=
          Finset.single_le_sum (fun j _ => norm_nonneg (ε i j)) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, ‖ε i j‖ :=
          Finset.single_le_sum (f := fun i => ∑ j, ‖ε i j‖)
            (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have he1 : (1 : ℝ) ≤ (l : ℝ) ^ e := one_le_pow₀ aux_sym_2961.le
  let Q : aux_sym_5046 m ℚ_[l] := aux_sym_274 (ω x)
  have h_step_40760 : Q = ∑ i, ((q i : ℚ) : ℚ_[l]) • (aux_sym_274 (ω (b i)) : aux_sym_5046 m ℚ_[l]) := by
    simp only [Q, x]
    rw [map_sum, sum_eq_of_finset_lem_140]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h_step_54697 : ω ((q i : ℚ) : F) = algebraMap ℚ (aux_sym_5046 m ℚ) (q i) := by
      rw [← eq_ratCast (algebraMap ℚ F) (q i)]
      exact ω.toRatAlgHom.commutes (q i)
    rw [map_mul, h_step_54697, ← Algebra.smul_def, aux_eq_lem_15931]
  let δ := ε - Q
  have h_step_19425 : δ = ∑ i, (c' i - ((q i : ℚ) : ℚ_[l])) • (aux_sym_274 (ω (b i)) : aux_sym_5046 m ℚ_[l]) := by
    simp only [δ]
    rw [hε', h_step_40760, ← Finset.sum_sub_distrib]
    simp_rw [sub_smul]
  have h_step_896 : aux_sym_8252 1 δ := by
    rw [h_step_19425]
    apply sum_mem_of_finset_lem_55 _ zero_le_one
    intro i _
    obtain ⟨A, hA⟩ := hO (b i)
    rw [hA]
    intro u v
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    have h2 := aux_lem_10223 (l := l) A u v
    calc _ ≤ 1 * 1 := mul_le_mul (aux_sym_1427 i) h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have aux_sym_1213 : Commute ε Q := hcomm ε hε Q ⟨ω x, ⟨x, rfl⟩, rfl⟩
  have hεδ : Commute ε δ := (Commute.refl ε).sub_right aux_sym_1213
  have h_step_17581 : ∀ N : ℕ, aux_sym_8252 ((l : ℝ) ^ e) (Q ^ N) := by
    intro N
    have h_step_17269 : Q = ε - δ := by simp only [δ]; abel
    rw [h_step_17269]
    exact aux_lem_27758 he1 h_step_20276 aux_sym_8526 h_step_896 hεδ N
  have h_step_1308 : ∀ N : ℕ, ∀ i j, ∃ z : ℤ, (l : ℚ) ^ e * ((ω x) ^ N) i j = z := by
    intro N i j
    obtain ⟨A, hA⟩ := hO (y ^ N)
    have hy' : ((y ^ N : 𝓞 F) : F) = ((l ^ (S * N) : ℕ) : F) * x ^ N := by
      have h0 : ((y ^ N : 𝓞 F) : F) = ((y : 𝓞 F) : F) ^ N := map_pow (algebraMap (𝓞 F) F) y N
      rw [h0, hyx, mul_pow]
      push_cast
      rw [pow_mul]
    have h1 : (aux_sym_3395 A) i j = ((l ^ (S * N) : ℕ) : ℚ) * ((ω x) ^ N) i j := by
      rw [← hA, hy', map_mul, map_natCast, map_pow, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]
    have h2 : ((ω x) ^ N) i j = (A i j : ℚ) / (l : ℚ) ^ (S * N) := by
      rw [eq_div_iff (pow_ne_zero _ h_step_17229)]
      have h3 : (aux_sym_3395 A) i j = (A i j : ℚ) := rfl
      rw [h3] at h1
      push_cast at h1
      rw [h1, mul_comm]
    have h4 := h_step_17581 N i j
    simp only [Q] at h4
    rw [← aux_eq_lem_9288] at h4
    have h5 : (aux_sym_274 ((ω x) ^ N) : aux_sym_5046 m ℚ_[l]) i j = ((((ω x) ^ N) i j : ℚ) : ℚ_[l]) := rfl
    rw [h5, h2] at h4
    obtain ⟨z, hz⟩ := eq_of_norm_lem_11 (l := l) (A i j) (S * N) e h4
    exact ⟨z, by rw [h2]; exact hz⟩
  let φ : aux_sym_5046 m ℤ →ₗ[ℤ] aux_sym_5046 m ℚ :=
    (AddMonoidHom.mk' (fun B : aux_sym_5046 m ℤ => ((l : ℚ) ^ e)⁻¹ • aux_sym_3395 B) (by
      intro B C
      rw [← smul_add]
      congr 1
      ext i j
      simp [aux_sym_3395])).toIntLinearMap
  have aux_sym_5406 : ∀ N : ℕ, (ω x) ^ N ∈ LinearMap.range φ := by
    intro N
    choose z hz using h_step_1308 N
    refine ⟨Matrix.of z, ?_⟩
    ext i j
    have h_step_35814 : ((l : ℚ) ^ e) ≠ 0 := pow_ne_zero _ h_step_17229
    show ((l : ℚ) ^ e)⁻¹ * (z i j : ℚ) = _
    rw [← hz i j]
    field_simp
  have hfg : (LinearMap.range φ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map φ
  haveI : IsNoetherian ℤ (LinearMap.range φ) := isNoetherian_of_fg_of_noetherian _ hfg
  have hle : Subalgebra.toSubmodule (Algebra.adjoin ℤ ({ω x} : Set (aux_sym_5046 m ℚ))) ≤ LinearMap.range φ := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro z hz
    obtain ⟨N, rfl⟩ := Submonoid.mem_closure_singleton.mp hz
    exact aux_sym_5406 N
  have h_step_43440 : IsIntegral ℤ (ω x) :=
    IsIntegral.of_mem_of_fg _ (Submodule.FG.of_le_of_isNoetherian hle) _ (Algebra.subset_adjoin rfl)
  have h_step_17582 : IsIntegral ℤ x := (isIntegral_algHom_iff ω.toIntAlgHom ω.injective).mp h_step_43440
  obtain ⟨A, hA⟩ := hO ⟨x, h_step_17582⟩
  have hA' : ω x = aux_sym_3395 A := hA
  have h_step_48372 : ε = Q + δ := by simp only [δ]; abel
  rw [h_step_48372]
  have h_step_31429 : Q = aux_sym_274 (aux_sym_3395 A) := by simp only [Q]; rw [hA']
  rw [h_step_31429]
  exact aux_lem_25569 (aux_lem_10223 A) h_step_896

end aux_sym_6671.E7
