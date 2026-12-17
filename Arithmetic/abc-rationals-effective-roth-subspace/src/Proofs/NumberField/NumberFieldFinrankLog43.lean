import Proofs.NumberField.NumberFieldMvpolyFinrankDefs7
import Proofs.NumberField.NumberFieldPlaceFinrankLe82
import Proofs.NumberField.NumberFieldFinrankAlgHomLe2

section

noncomputable section

namespace aux_sym_4781.AuxNs3872

open NumberField Module
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

variable {F : Type} [Field F] [NumberField F]

private def auxDef_10380 (F : Type) [Field F] [NumberField F] (r : ℕ) : ℝ :=
  ((auxDef_12330 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) * aux_sym_5167.aux_sym_349.aux_sym_7133 F

private theorem finrank_eq_lem_21 (r : ℕ) :
    (auxDef_4765 (finrank ℚ F) r : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F = 100 * auxDef_10380 F r := by
  have h : (auxDef_4765 (finrank ℚ F) r : ℝ) =
      100 * ((auxDef_12330 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) := by
    simp only [auxDef_4765]
    push_cast
    ring
  rw [auxDef_10380, h, mul_assoc]

private theorem finrank_le_lem_56 : (1 : ℝ) ≤ finrank ℚ F :=
  Nat.one_le_cast.mpr Module.finrank_pos

private theorem finrank_le_lem_28 {r : ℕ} (hr : 2 ≤ r) :
    aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ auxDef_10380 F r ∧ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ auxDef_10380 F r ∧
      r * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ auxDef_10380 F r ∧
      r * finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ auxDef_10380 F r ∧
      (r : ℝ) ^ 4 * finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ auxDef_10380 F r ∧
      (r : ℝ) ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ auxDef_10380 F r ∧
      auxDef_12330 (finrank ℚ F) * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ auxDef_10380 F r := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have h_step_45546 : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ hr1 (by norm_num)
  have h1 : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right h_step_45546 (by linarith)
  have h2 : (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    le_mul_of_one_le_left (by linarith) (hr1.trans h_step_45546)
  have key : ∀ c : ℝ, c ≤ (auxDef_12330 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4 →
      c * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ auxDef_10380 F r :=
    fun c hc => mul_le_mul_of_nonneg_right hc (by linarith [le_of_number_field_lem_89 F])
  have h_step_53533 := key 1 (by linarith)
  rw [one_mul] at h_step_53533
  refine ⟨h_step_53533, key _ (by linarith), key _ (by linarith),
    key _ (by linarith), key _ (by linarith), key _ (by linarith), key _ (by linarith)⟩

private theorem aux_le_lem_5493 {r : ℕ} (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

private theorem aux_le_lem_6344 (n : ℤ) (y : 𝓞 F) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 ((n : 𝓞 F) * y) ≤ aux_sym_5167.aux_sym_17 n + aux_sym_5167.aux_sym_349.aux_sym_2211 y := by
  have := aux_le_lem_1580 (n : 𝓞 F) y
  rwa [aux_sym_3995] at this

private theorem prod_le_lem_57 {r : ℕ} (hr : 2 ≤ r) {u : Fin (r ^ 2 + 1) → 𝓞 F} {n : ℤ}
    {y : 𝓞 F} (h : numberFieldFinrankIdealDef_17 r u n y) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 (∏ j, u j ^ ex r j) ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 y + (r : ℝ) ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 (∏ j, u j ^ (ex r j - 1)) ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 y + (r : ℝ) ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧
      ∀ j, aux_sym_5167.aux_sym_349.aux_sym_2211 (u j) ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 y + (r : ℝ) ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  refine ⟨h.2.1 _ fun _ => le_rfl, h.2.1 _ fun _ => Nat.sub_le _ _, fun j => ?_⟩
  have := h.2.1 (Pi.single j 1) fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simpa using aux_le_lem_5493 hr i
    · simp [hij]
  rwa [show ∏ i, u i ^ (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i = u j by
    simp [Pi.single_apply, pow_ite]] at this

private theorem aux_le_lem_7168 {r : ℕ} {ζ α y : 𝓞 F} {s : ℤ}
    (h : numberFieldFinrankLogDef_95 r ζ α s y) (hy : y ≠ 0) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 (y * ζ ^ r) ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 y + r * aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  have : aux_sym_4393 y / finrank ℚ F ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 y := by
    rw [div_le_iff₀ (by linarith [finrank_le_lem_56 (F := F)]), mul_comm]
    exact (finrank_le_lem_39 y hy).2
  exact h.2.1.trans (add_le_add_left this _)

section AuxNs4832

variable {r : ℕ} {X : F} {R : AuxNs5025 F r}

private theorem aux_le_lem_6347 (hr : 2 ≤ r) (hR : R.AuxNs377 X) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 R.a ≤ aux_sym_4157.ht X + 6 * auxDef_10380 F r ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 (R.c - R.a) ≤ aux_sym_4157.ht X + 6 * auxDef_10380 F r ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 R.c ≤ aux_sym_4157.ht X + 6 * auxDef_10380 F r := by
  obtain ⟨h_step_53533, h_step_32647, -⟩ := finrank_le_lem_28 (F := F) hr
  have hd : (finrank ℚ F : ℝ) ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F :=
    le_mul_of_one_le_right (by positivity) (le_of_number_field_lem_89 F)
  have := le_of_number_field_lem_89 F
  exact ⟨by linarith [hR.aux_sym_10261], by linarith [hR.aux_sym_1749], by linarith [hR.aux_sym_10091]⟩

private theorem aux_le_lem_958 (hr : 2 ≤ r) (hR : R.AuxNs377 X) :
    aux_sym_5167.aux_sym_17 (R.aux_sym_6198 ^ r) ≤ auxDef_10380 F r ∧ aux_sym_5167.aux_sym_17 (R.aux_sym_6682 ^ r) ≤ auxDef_10380 F r ∧
      aux_sym_5167.aux_sym_17 R.aux_sym_2268 ≤ auxDef_10380 F r ∧ aux_sym_5167.aux_sym_17 R.nb ≤ auxDef_10380 F r ∧
      aux_sym_5167.aux_sym_17 R.aux_sym_6833 ≤ auxDef_10380 F r ∧ aux_sym_5167.aux_sym_17 R.M₀ ≤ 2 * auxDef_10380 F r := by
  obtain ⟨-, h_step_32647, -, h_step_5781, h_step_3249, -, h_step_33461⟩ := finrank_le_lem_28 (F := F) hr
  obtain ⟨hna, hnb, hnc, hsa, aux_sym_8090, h_step_7816⟩ := R.hn
  have aux_sym_5406 (s : ℤ) (hs : s ≠ 0) (h : Real.log |(s : ℝ)| ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F) :
      aux_sym_5167.aux_sym_17 (s ^ r) ≤ auxDef_10380 F r := by
    have := aux_le_lem_3017 s r
    rw [log_eq_lem_35 _ hs] at this
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hint (s : ℤ) (hs : s ≠ 0)
      (h : Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F) :
      aux_sym_5167.aux_sym_17 s ≤ auxDef_10380 F r := by
    rw [log_eq_lem_35 _ hs]
    linarith
  refine ⟨aux_sym_5406 _ hsa hR.aux_sym_5893.1, aux_sym_5406 _ aux_sym_8090 hR.aux_sym_6092.1, hint _ hna hR.aux_sym_6198.1, hint _ hnb hR.aux_sym_6682.1,
    hint _ hnc hR.sc.1, ?_⟩
  rw [log_eq_lem_35 _ h_step_7816]
  linarith [hR.aux_sym_9591, hR.gcd]

private theorem aux_le_lem_10072 (hr : 2 ≤ r) (hR : R.AuxNs377 X) :
    aux_sym_5167.aux_sym_17 R.auxDef_5125 ≤ 5 * auxDef_10380 F r ∧ aux_sym_5167.aux_sym_17 R.aux_sym_226 ≤ 7 * auxDef_10380 F r := by
  obtain ⟨h_step_5701, h_step_30979, h_step_4768, h_step_2886, h_step_3966, h_step_12016⟩ := aux_le_lem_958 hr hR
  have h : aux_sym_5167.aux_sym_17 R.auxDef_5125 ≤ 5 * auxDef_10380 F r := by
    unfold AuxNs5025.auxDef_5125
    linarith [aux_le_lem_10091 (R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb) R.aux_sym_6833,
      aux_le_lem_10091 (R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r * R.aux_sym_2268) R.nb, aux_le_lem_10091 (R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r) R.aux_sym_2268,
      aux_le_lem_10091 (R.aux_sym_6198 ^ r) (R.aux_sym_6682 ^ r)]
  refine ⟨h, ?_⟩
  unfold AuxNs5025.aux_sym_226
  linarith [aux_le_lem_10091 R.M₀ R.auxDef_5125]

private theorem aux_le_lem_5746 (hr : 2 ≤ r) (hR : R.AuxNs377 X) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274) ≤ aux_sym_4157.ht X / r + 4 * auxDef_10380 F r ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246) ≤ aux_sym_4157.ht X / r + 4 * auxDef_10380 F r := by
  obtain ⟨hla, hlb, -⟩ := aux_le_lem_6347 hr hR
  obtain ⟨h_step_53533, h_step_32647, -⟩ := finrank_le_lem_28 (F := F) hr
  have aux_sym_4352 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hT : 0 ≤ auxDef_10380 F r := by linarith [le_of_number_field_lem_89 F]
  have aux_sym_2075 (y : 𝓞 F) (hy : aux_sym_5167.aux_sym_349.aux_sym_2211 y ≤ aux_sym_4157.ht X + 6 * auxDef_10380 F r) :
      aux_sym_5167.aux_sym_349.aux_sym_2211 y / r ≤ aux_sym_4157.ht X / r + 3 * auxDef_10380 F r := by
    have h2 : 6 * auxDef_10380 F r / r ≤ 3 * auxDef_10380 F r := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left aux_sym_4352 hT]
    calc aux_sym_5167.aux_sym_349.aux_sym_2211 y / r ≤ (aux_sym_4157.ht X + 6 * auxDef_10380 F r) / r :=
          div_le_div_of_nonneg_right hy (by linarith)
      _ = aux_sym_4157.ht X / r + 6 * auxDef_10380 F r / r := add_div _ _ _
      _ ≤ aux_sym_4157.ht X / r + 3 * auxDef_10380 F r := add_le_add_right h2 _
  constructor
  · calc aux_sym_5167.aux_sym_349.aux_sym_2211 R.α ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 R.a / r + finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F := hR.aux_sym_5893.2.2
      _ ≤ aux_sym_4157.ht X / r + 3 * auxDef_10380 F r + auxDef_10380 F r := add_le_add (aux_sym_2075 _ hla) h_step_32647
      _ = aux_sym_4157.ht X / r + 4 * auxDef_10380 F r := by ring
  · calc aux_sym_5167.aux_sym_349.aux_sym_2211 R.β ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 (R.c - R.a) / r + finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F := hR.aux_sym_6092.2.2
      _ ≤ aux_sym_4157.ht X / r + 3 * auxDef_10380 F r + auxDef_10380 F r := add_le_add (aux_sym_2075 _ hlb) h_step_32647
      _ = aux_sym_4157.ht X / r + 4 * auxDef_10380 F r := by ring

private theorem aux_le_lem_7558 (hr : 2 ≤ r) (hR : R.AuxNs377 X) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 (R.a * R.ζ ^ r) ≤ aux_sym_4157.ht X + 7 * auxDef_10380 F r ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 ((R.c - R.a) * R.ξ ^ r) ≤ aux_sym_4157.ht X + 7 * auxDef_10380 F r := by
  obtain ⟨hla, hlb, -⟩ := aux_le_lem_6347 hr hR
  obtain ⟨-, -, aux_sym_4508, -⟩ := finrank_le_lem_28 (F := F) hr
  exact ⟨by linarith [aux_le_lem_7168 hR.aux_sym_5893 hR.ha],
    by linarith [aux_le_lem_7168 hR.aux_sym_6092 hR.hb]⟩

private theorem aux_le_lem_8538 (hr : 2 ≤ r) (hR : R.AuxNs377 X) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275) ≤ aux_sym_4157.ht X + 18 * auxDef_10380 F r ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389) ≤ aux_sym_4157.ht X + 18 * auxDef_10380 F r := by
  obtain ⟨h_step_5701, h_step_30979, h_step_4768, h_step_2886, h_step_3966, -⟩ := aux_le_lem_958 hr hR
  obtain ⟨-, h_step_34493⟩ := aux_le_lem_10072 hr hR
  obtain ⟨h_step_12964, h_step_55713⟩ := aux_le_lem_7558 hr hR
  constructor
  · have e : auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 =
        ((R.aux_sym_226 * (R.aux_sym_6682 ^ r * R.nb * R.aux_sym_6833 * R.aux_sym_2268) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      change (R.aux_sym_226 : 𝓞 F) * R.aux_decl_734 * R.auxDef_11349 = _
      unfold AuxNs5025.auxDef_11349 AuxNs5025.aux_decl_734
      push_cast
      linear_combination (-((R.aux_sym_226 : 𝓞 F) * R.ζ ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.nb * R.aux_sym_6833)) * R.aux_sym_10896
    rw [e]
    linarith [aux_le_lem_6344 (R.aux_sym_226 * (R.aux_sym_6682 ^ r * R.nb * R.aux_sym_6833 * R.aux_sym_2268)) (R.a * R.ζ ^ r),
      aux_le_lem_10091 R.aux_sym_226 (R.aux_sym_6682 ^ r * R.nb * R.aux_sym_6833 * R.aux_sym_2268),
      aux_le_lem_10091 (R.aux_sym_6682 ^ r * R.nb * R.aux_sym_6833) R.aux_sym_2268,
      aux_le_lem_10091 (R.aux_sym_6682 ^ r * R.nb) R.aux_sym_6833, aux_le_lem_10091 (R.aux_sym_6682 ^ r) R.nb]
  · have e : auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 =
        ((R.aux_sym_226 * (R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.aux_sym_6833 * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      change (R.aux_sym_226 : 𝓞 F) * R.aux_decl_531 * R.auxDef_12474 = _
      unfold AuxNs5025.auxDef_12474 AuxNs5025.aux_decl_531
      push_cast
      linear_combination (-((R.aux_sym_226 : 𝓞 F) * R.ξ ^ r * (R.aux_sym_6198 : 𝓞 F) ^ r * R.aux_sym_2268 * R.aux_sym_6833)) * R.aux_sym_8738
    rw [e]
    linarith [aux_le_lem_6344 (R.aux_sym_226 * (R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.aux_sym_6833 * R.nb)) ((R.c - R.a) * R.ξ ^ r),
      aux_le_lem_10091 R.aux_sym_226 (R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.aux_sym_6833 * R.nb),
      aux_le_lem_10091 (R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.aux_sym_6833) R.nb,
      aux_le_lem_10091 (R.aux_sym_6198 ^ r * R.aux_sym_2268) R.aux_sym_6833, aux_le_lem_10091 (R.aux_sym_6198 ^ r) R.aux_sym_2268]

private theorem aux_le_lem_2872 (hr : 2 ≤ r) (hR : R.AuxNs377 X) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.a) ≤ aux_sym_4157.ht X + 18 * auxDef_10380 F r ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.b) ≤ aux_sym_4157.ht X + 18 * auxDef_10380 F r ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.c) ≤ aux_sym_4157.ht X + 18 * auxDef_10380 F r ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.m) ≤ 14 * auxDef_10380 F r := by
  obtain ⟨hla, hlb, hlc⟩ := aux_le_lem_6347 hr hR
  obtain ⟨h_step_6419, h_step_34493⟩ := aux_le_lem_10072 hr hR
  have h (y : 𝓞 F) (hy : aux_sym_5167.aux_sym_349.aux_sym_2211 y ≤ aux_sym_4157.ht X + 6 * auxDef_10380 F r) :
      aux_sym_5167.aux_sym_349.aux_sym_2211 ((R.aux_sym_226 : 𝓞 F) * (R.auxDef_5125 : 𝓞 F) * y) ≤
        aux_sym_4157.ht X + 18 * auxDef_10380 F r := by
    rw [← Int.cast_mul]
    linarith [aux_le_lem_6344 (R.aux_sym_226 * R.auxDef_5125) y, aux_le_lem_10091 R.aux_sym_226 R.auxDef_5125]
  refine ⟨h _ hla, h _ hlb, h _ hlc, ?_⟩
  change aux_sym_5167.aux_sym_349.aux_sym_2211 ((R.aux_sym_226 : 𝓞 F) ^ 2) ≤ _
  rw [← Int.cast_pow, aux_sym_3995]
  have := aux_le_lem_3017 R.aux_sym_226 2
  norm_num at this
  linarith

private theorem finrank_le_lem_51 (hr : 2 ≤ r) (hR : R.AuxNs377 X) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 R.auxDef_11349 ≤ finrank ℚ F * aux_sym_4157.ht X + 11 * (finrank ℚ F * auxDef_10380 F r) ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 R.auxDef_12474 ≤ finrank ℚ F * aux_sym_4157.ht X + 11 * (finrank ℚ F * auxDef_10380 F r) ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 R.auxDef_8950 ≤ finrank ℚ F * aux_sym_4157.ht X + 12 * (finrank ℚ F * auxDef_10380 F r) := by
  obtain ⟨h_step_53533, -, -, -, -, h_step_11104, -⟩ := finrank_le_lem_28 (F := F) hr
  obtain ⟨h_step_5701, h_step_30979, h_step_4768, h_step_2886, h_step_3966, -⟩ := aux_le_lem_958 hr hR
  obtain ⟨hla, hlb, hlc⟩ := aux_le_lem_6347 hr hR
  obtain ⟨h_step_12964, h_step_55713⟩ := aux_le_lem_7558 hr hR
  obtain ⟨hU, -⟩ := prod_le_lem_57 hr hR.aux_sym_6198
  obtain ⟨hV, -⟩ := prod_le_lem_57 hr hR.aux_sym_6682
  obtain ⟨hW, -⟩ := prod_le_lem_57 hr hR.sc
  obtain ⟨hna, hnb, hnc, -⟩ := R.hn
  have hd := finrank_le_lem_56 (F := F)
  have aux_sym_1538 : (0 : ℝ) ≤ finrank ℚ F - 1 := by linarith
  have h_step_53920 : auxDef_10380 F r ≤ finrank ℚ F * auxDef_10380 F r :=
    le_mul_of_one_le_left (by linarith [le_of_number_field_lem_89 F]) hd
  have h_step_23455 : ∏ j, R.aux_sym_692 j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.aux_sym_10896 ▸ mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha)
  have hV0 : ∏ j, R.ub j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.aux_sym_8738 ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb)
  have h_step_30850 : ∏ j, R.aux_sym_10152 j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.aux_sym_4538 ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc)
  have la₂ : aux_sym_5167.aux_sym_349.aux_sym_2211 (R.ζ ^ r * R.a₂) ≤
      finrank ℚ F * aux_sym_4157.ht X + 8 * (finrank ℚ F * auxDef_10380 F r) := by
    have := finrank_le_lem_19 (R.ζ ^ r * R.a₂) _ h_step_23455
    rw [show R.ζ ^ r * R.a₂ * ∏ j, R.aux_sym_692 j ^ ex r j = (R.aux_sym_2268 : 𝓞 F) * (R.a * R.ζ ^ r) by
      linear_combination (-(R.ζ ^ r)) * R.aux_sym_10896] at this
    linarith [aux_le_lem_6344 R.aux_sym_2268 (R.a * R.ζ ^ r),
      mul_le_mul_of_nonneg_left (hU.trans (by linarith : _ ≤ aux_sym_4157.ht X + 7 * auxDef_10380 F r)) aux_sym_1538]
  have lb₂ : aux_sym_5167.aux_sym_349.aux_sym_2211 (R.ξ ^ r * R.b₂) ≤
      finrank ℚ F * aux_sym_4157.ht X + 8 * (finrank ℚ F * auxDef_10380 F r) := by
    have := finrank_le_lem_19 (R.ξ ^ r * R.b₂) _ hV0
    rw [show R.ξ ^ r * R.b₂ * ∏ j, R.ub j ^ ex r j = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) by
      linear_combination (-(R.ξ ^ r)) * R.aux_sym_8738] at this
    linarith [aux_le_lem_6344 R.nb ((R.c - R.a) * R.ξ ^ r),
      mul_le_mul_of_nonneg_left (hV.trans (by linarith : _ ≤ aux_sym_4157.ht X + 7 * auxDef_10380 F r)) aux_sym_1538]
  have h_step_34672 : aux_sym_5167.aux_sym_349.aux_sym_2211 R.c₂ ≤ finrank ℚ F * aux_sym_4157.ht X + 8 * (finrank ℚ F * auxDef_10380 F r) := by
    have := finrank_le_lem_19 R.c₂ _ h_step_30850
    rw [show R.c₂ * ∏ j, R.aux_sym_10152 j ^ ex r j = (R.aux_sym_6833 : 𝓞 F) * R.c by rw [R.aux_sym_4538, mul_comm]] at this
    linarith [aux_le_lem_6344 R.aux_sym_6833 R.c, le_of_number_field_lem_89 F,
      mul_le_mul_of_nonneg_left (hW.trans (by linarith : _ ≤ aux_sym_4157.ht X + 7 * auxDef_10380 F r)) aux_sym_1538]
  refine ⟨?_, ?_, ?_⟩
  · rw [show R.auxDef_11349 = ((R.aux_sym_6682 ^ r * R.nb * R.aux_sym_6833 : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) by
      unfold AuxNs5025.auxDef_11349; push_cast; ring]
    linarith [aux_le_lem_6344 (R.aux_sym_6682 ^ r * R.nb * R.aux_sym_6833) (R.ζ ^ r * R.a₂),
      aux_le_lem_10091 (R.aux_sym_6682 ^ r * R.nb) R.aux_sym_6833, aux_le_lem_10091 (R.aux_sym_6682 ^ r) R.nb]
  · rw [show R.auxDef_12474 = ((R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.aux_sym_6833 : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) by
      unfold AuxNs5025.auxDef_12474; push_cast; ring]
    linarith [aux_le_lem_6344 (R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.aux_sym_6833) (R.ξ ^ r * R.b₂),
      aux_le_lem_10091 (R.aux_sym_6198 ^ r * R.aux_sym_2268) R.aux_sym_6833, aux_le_lem_10091 (R.aux_sym_6198 ^ r) R.aux_sym_2268]
  · rw [show R.auxDef_8950 = ((R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb : ℤ) : 𝓞 F) * R.c₂ by
      unfold AuxNs5025.auxDef_8950; push_cast; ring]
    linarith [aux_le_lem_6344 (R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb) R.c₂,
      aux_le_lem_10091 (R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r * R.aux_sym_2268) R.nb, aux_le_lem_10091 (R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r) R.aux_sym_2268,
      aux_le_lem_10091 (R.aux_sym_6198 ^ r) (R.aux_sym_6682 ^ r)]

private theorem finrank_le_lem_36 (hr : 2 ≤ r) (hR : R.AuxNs377 X) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 R.t₀ ≤ 2 * (finrank ℚ F * aux_sym_4157.ht X) + 11 * (finrank ℚ F * auxDef_10380 F r) ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 (R.s₀ + R.t₀) ≤
        2 * (finrank ℚ F * aux_sym_4157.ht X) + 12 * (finrank ℚ F * auxDef_10380 F r) := by
  obtain ⟨h_step_53533, h_step_32647, -, -, -, -, h_step_33461⟩ := finrank_le_lem_28 (F := F) hr
  obtain ⟨-, -, -, -, -, h_step_12016⟩ := aux_le_lem_958 hr hR
  obtain ⟨hla, -, hlc⟩ := aux_le_lem_6347 hr hR
  have hd := finrank_le_lem_56 (F := F)
  have h_step_53920 : auxDef_10380 F r ≤ finrank ℚ F * auxDef_10380 F r :=
    le_mul_of_one_le_left (by linarith [le_of_number_field_lem_89 F]) hd
  have hc := mul_le_mul_of_nonneg_left hR.aux_sym_10091 (by linarith : (0 : ℝ) ≤ finrank ℚ F)
  have hc0 := mul_nonneg (by linarith : (0 : ℝ) ≤ finrank ℚ F) (le_of_number_field_lem_92 R.c)
  have ls₀ : aux_sym_5167.aux_sym_349.aux_sym_2211 R.s₀ ≤ finrank ℚ F * aux_sym_4157.ht X + 2 * (finrank ℚ F * auxDef_10380 F r) := by
    linarith [hR.aux_sym_2143]
  have h_step_49743 : aux_sym_5167.aux_sym_349.aux_sym_2211 R.t₀ ≤
      2 * (finrank ℚ F * aux_sym_4157.ht X) + 11 * (finrank ℚ F * auxDef_10380 F r) := by
    have := finrank_le_lem_19 R.t₀ R.c R.hc
    rw [show R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) by linear_combination R.aux_sym_8077] at this
    have hsum := aux_le_lem_6634 (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [aux_sym_3995, aux_eq_lem_4033] at hsum
    linarith [max_le_add_of_nonneg (aux_le_lem_9618 R.M₀) (le_of_number_field_lem_92 (R.s₀ * R.a)),
      aux_le_lem_1580 R.s₀ R.a, mul_le_mul_of_nonneg_left hlc (by linarith : (0 : ℝ) ≤ finrank ℚ F - 1),
      le_of_number_field_lem_89 F]
  have hmax : max (aux_sym_5167.aux_sym_349.aux_sym_2211 R.s₀) (aux_sym_5167.aux_sym_349.aux_sym_2211 R.t₀) ≤
      2 * (finrank ℚ F * aux_sym_4157.ht X) + 11 * (finrank ℚ F * auxDef_10380 F r) :=
    max_le (by linarith [le_of_number_field_lem_89 F]) h_step_49743
  exact ⟨h_step_49743, by linarith [aux_le_lem_6634 R.s₀ R.t₀, le_of_number_field_lem_89 F]⟩

private theorem finrank_le_lem_8 (hr : 2 ≤ r) (hR : R.AuxNs377 X)
    (h_step_34892 : 100 * auxDef_10380 F r ≤ aux_sym_4157.ht X) (x : aux_sym_5167.aux_sym_349.AuxStruct24 r) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R x) ≤ 10 * finrank ℚ F * aux_sym_4157.ht X := by
  obtain ⟨h_step_53533, -, -, -, -, h_step_11104, -⟩ := finrank_le_lem_28 (F := F) hr
  obtain ⟨hla, hlb, hlc⟩ := aux_le_lem_6347 hr hR
  obtain ⟨h_step_18558, h_step_22587⟩ := aux_le_lem_8538 hr hR
  obtain ⟨la, lb, lc, lm⟩ := aux_le_lem_2872 hr hR
  obtain ⟨la₁, lb₁, h_step_6262⟩ := finrank_le_lem_51 hr hR
  obtain ⟨h_step_49743, aux_sym_6499⟩ := finrank_le_lem_36 hr hR
  obtain ⟨-, ga, aux_sym_692⟩ := prod_le_lem_57 hr hR.aux_sym_6198
  obtain ⟨-, gb, ub⟩ := prod_le_lem_57 hr hR.aux_sym_6682
  obtain ⟨-, gc, aux_sym_10152⟩ := prod_le_lem_57 hr hR.sc
  have hd := finrank_le_lem_56 (F := F)
  have hL := le_of_number_field_lem_89 F
  have hT : 0 ≤ auxDef_10380 F r := by linarith
  have hH : 0 ≤ aux_sym_4157.ht X := by linarith
  have h_step_53920 : auxDef_10380 F r ≤ finrank ℚ F * auxDef_10380 F r := le_mul_of_one_le_left hT hd
  have h_step_39596 : aux_sym_4157.ht X ≤ finrank ℚ F * aux_sym_4157.ht X := le_mul_of_one_le_left hH hd
  have h_step_48687 : 100 * (finrank ℚ F * auxDef_10380 F r) ≤ finrank ℚ F * aux_sym_4157.ht X := by
    linarith [mul_le_mul_of_nonneg_left h_step_34892 (by linarith : (0 : ℝ) ≤ finrank ℚ F)]
  obtain ⟨lα, h_step_54977⟩ : aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274) ≤ aux_sym_4157.ht X + 4 * auxDef_10380 F r ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246) ≤ aux_sym_4157.ht X + 4 * auxDef_10380 F r := by
    have h_step_5067 : aux_sym_4157.ht X / r ≤ aux_sym_4157.ht X :=
      div_le_self hH (by exact_mod_cast (by omega : 1 ≤ r))
    obtain ⟨lα, h_step_54977⟩ := aux_le_lem_5746 hr hR
    exact ⟨lα.trans (add_le_add_left h_step_5067 _), h_step_54977.trans (add_le_add_left h_step_5067 _)⟩
  rcases x with i | i | ⟨v, j⟩
  · fin_cases i
    · exact lα.trans (by linarith)
    · exact h_step_54977.trans (by linarith)
    · exact h_step_18558.trans (by linarith)
    · exact h_step_22587.trans (by linarith)
    · exact la.trans (by linarith)
    · exact lb.trans (by linarith)
    · exact lc.trans (by linarith)
    · exact lm.trans (by linarith)
    · exact h_step_49743.trans (by linarith)
    · exact aux_sym_6499.trans (by linarith)
    · change aux_sym_5167.aux_sym_349.aux_sym_2211 R.prodDef_60 ≤ _
      unfold AuxNs5025.prodDef_60
      linarith [aux_le_lem_1580 ((∏ j, R.aux_sym_692 j ^ (ex r j - 1)) * ∏ j, R.ub j ^ (ex r j - 1))
          (∏ j, R.aux_sym_10152 j ^ (ex r j - 1)),
        aux_le_lem_1580 (∏ j, R.aux_sym_692 j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))]
  · fin_cases i
    · change aux_sym_5167.aux_sym_349.aux_sym_2211 (R.t₀ * R.auxDef_12474 * R.auxDef_8950) ≤ _
      linarith [aux_le_lem_1580 (R.t₀ * R.auxDef_12474) R.auxDef_8950, aux_le_lem_1580 R.t₀ R.auxDef_12474]
    · change aux_sym_5167.aux_sym_349.aux_sym_2211 ((R.s₀ + R.t₀) * R.auxDef_11349 * R.auxDef_8950) ≤ _
      linarith [aux_le_lem_1580 ((R.s₀ + R.t₀) * R.auxDef_11349) R.auxDef_8950,
        aux_le_lem_1580 (R.s₀ + R.t₀) R.auxDef_11349]
    · change aux_sym_5167.aux_sym_349.aux_sym_2211 (R.t₀ * R.auxDef_12474 * R.auxDef_11349 -
        (R.s₀ + R.t₀) * R.auxDef_11349 * R.auxDef_12474) ≤ _
      have hsub := aux_le_lem_6634 (R.t₀ * R.auxDef_12474 * R.auxDef_11349)
        (-((R.s₀ + R.t₀) * R.auxDef_11349 * R.auxDef_12474))
      rw [aux_eq_lem_4033, ← sub_eq_add_neg] at hsub
      have hmax : max (aux_sym_5167.aux_sym_349.aux_sym_2211 (R.t₀ * R.auxDef_12474 * R.auxDef_11349))
          (aux_sym_5167.aux_sym_349.aux_sym_2211 ((R.s₀ + R.t₀) * R.auxDef_11349 * R.auxDef_12474)) ≤
          4 * (finrank ℚ F * aux_sym_4157.ht X) + 34 * (finrank ℚ F * auxDef_10380 F r) :=
        max_le
          (by linarith [aux_le_lem_1580 (R.t₀ * R.auxDef_12474) R.auxDef_11349, aux_le_lem_1580 R.t₀ R.auxDef_12474])
          (by linarith [aux_le_lem_1580 ((R.s₀ + R.t₀) * R.auxDef_11349) R.auxDef_12474,
            aux_le_lem_1580 (R.s₀ + R.t₀) R.auxDef_11349])
      linarith
  · fin_cases v
    · exact (aux_sym_692 j).trans (by linarith)
    · exact (ub j).trans (by linarith)
    · exact (aux_sym_10152 j).trans (by linarith)

end AuxNs4832

theorem finrank_le_of_number_field_lem_8 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (X : F)
    (R : AuxNs5025 F r) (hR : R.AuxNs377 X)
    (h_step_34892 : (auxDef_4765 (finrank ℚ F) r : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ aux_sym_4157.ht X) :
    (∀ x, aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R x) ≤ 10 * finrank ℚ F * aux_sym_4157.ht X) ∧
      (∀ x ∈ ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389, aux_sym_5167.aux_sym_349.AuxStruct24.a, aux_sym_5167.aux_sym_349.AuxStruct24.b, aux_sym_5167.aux_sym_349.AuxStruct24.c} :
          Set (aux_sym_5167.aux_sym_349.AuxStruct24 r)),
        aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R x) ≤ aux_sym_4157.ht X + auxDef_4765 (finrank ℚ F) r * aux_sym_5167.aux_sym_349.aux_sym_7133 F) ∧
      (aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274) ≤
          aux_sym_4157.ht X / r + auxDef_4765 (finrank ℚ F) r * aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧
        aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246) ≤
          aux_sym_4157.ht X / r + auxDef_4765 (finrank ℚ F) r * aux_sym_5167.aux_sym_349.aux_sym_7133 F) ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_2471 R aux_sym_5167.aux_sym_349.AuxStruct24.m) ≤ auxDef_4765 (finrank ℚ F) r * aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  rw [finrank_eq_lem_21] at h_step_34892 ⊢
  obtain ⟨h_step_18558, h_step_22587⟩ := aux_le_lem_8538 hr hR
  obtain ⟨la, lb, lc, lm⟩ := aux_le_lem_2872 hr hR
  have hT : 0 ≤ auxDef_10380 F r := by
    linarith [(finrank_le_lem_28 (F := F) hr).1, le_of_number_field_lem_89 F]
  refine ⟨finrank_le_lem_8 hr hR h_step_34892, fun x hx => ?_, ?_, by linarith⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> linarith
  · have h4 : 4 * auxDef_10380 F r ≤ 100 * auxDef_10380 F r := by linarith
    obtain ⟨lα, h_step_54977⟩ := aux_le_lem_5746 hr hR
    exact ⟨lα.trans (add_le_add_right h4 _), h_step_54977.trans (add_le_add_right h4 _)⟩

end aux_sym_4781.AuxNs3872
