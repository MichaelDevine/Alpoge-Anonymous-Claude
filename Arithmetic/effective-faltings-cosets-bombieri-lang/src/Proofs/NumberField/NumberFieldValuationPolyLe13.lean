module
public import Proofs.NumberField.NumberFieldMvpolyPoly91
import Proofs.NumberField.NumberFieldPlaceFinrankLt5
import Proofs.General.AuxLemmas1167
import Proofs.MvPolynomial.MvpolyPolyAlgHom42

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField IsDedekindDomain aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs5658

private theorem aux_le_lem_2924 {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; nlinarith

private theorem aux_lt_lem_1239 {k C E : ℕ} (hk : 2 * (C + E + 2) ≤ k) :
    E * (k + C + 1) < 2 ^ k := by
  refine lt_of_lt_of_le ?_ (aux_le_lem_2924 (by omega))
  nlinarith [Nat.mul_le_mul (show 2 * E ≤ k by omega) (show 2 * (k + C + 1) ≤ 3 * k by omega)]

private theorem aux_le_lem_2231 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    10 + G g + 2 * (G g + (G (G (g + 10)) + G (g + 10) + G g + g + 1 +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1)) + 2) ≤ G' g := by
  have hG := h.1
  have h_step_42554 : 10 ≤ G^[2] g := le_trans (by norm_num) (hG.aux_le_lem_4309 g)
  have h1 : g + 10 ≤ G^[3] g := hG.aux_sym_266 (hG.aux_sym_582 2 g) h_step_42554
  have h2 : G (g + 10) ≤ G^[4] g := hG.aux_le_lem_6 h1
  have h3 : G (G (g + 10)) ≤ G^[5] g := hG.aux_le_lem_6 h2
  have h4 : G (g + 10) ≤ G^[5] g := hG.up h2 (by norm_num)
  have h5 : G g ≤ G^[5] g := hG.up (hG.aux_le_lem_6 (hG.aux_sym_582 0 g)) (by norm_num)
  have aux_sym_10106 : g ≤ G^[5] g := hG.aux_sym_582 5 g
  have h7 : 1 ≤ G^[5] g := hG.up (le_trans (by norm_num) (hG.aux_le_lem_4309 g)) (by norm_num)
  have h_step_21241 : 37 ≤ G^[6] g := hG.up (le_trans (by norm_num) (hG.aux_le_lem_4309 g)) (by norm_num)
  have h_step_256 : 37 * (G^[5] g * G^[5] g) ≤ G^[7] g := hG.aux_sym_351 h_step_21241 (hG.aux_sym_351 le_rfl le_rfl)
  refine h.le (i := 7) (le_trans ?_ h_step_256) (by norm_num)
  nlinarith [Nat.mul_le_mul h4 h4]

section Field

variable {F : Type} [Field F] [NumberField F]

private theorem aux_eq_zero_lem_506 {x : Fin 2 → F} (hx : x 1 = 0) : finrankDef_38 x = 0 := by
  have hx' : x = ![x 0, 0] := by
    ext j
    fin_cases j <;> simp [hx]
  rw [finrankDef_38, hx', Height.logHeight_cons_cons_zero, Height.logHeight_eq_zero_of_subsingleton,
    zero_div]

private theorem le_of_poly_finset_lem_5 {P : Polynomial F} {a : F}
    (U : Finset (HeightOneSpectrum (𝓞 F)))
    (hU : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 →
      v.valuation F (P.eval a) < 1 → v ∈ U) :
    aux_sym_6625 P a ≤ aux_decl_841 U := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1}.Finite :=
    U.finite_toSet.subset fun v aux_sym_6589 => hU v aux_sym_6589.1 aux_sym_6589.2
  rw [aux_sym_6625, aux_decl_841]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
    v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1}, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v aux_sym_6589 => ?_)
    fun v _ _ => Real.log_natCast_nonneg _
  rw [Set.Finite.mem_toFinset] at aux_sym_6589
  exact hU v aux_sym_6589.1 aux_sym_6589.2

private theorem aux_iff_lem_915 {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : AuxNs3584 v β (c • x) ↔ AuxNs3584 v β x := by
  have aux_sym_6589 : 0 < v.valuation F c := (Valuation.pos_iff _).2 hc
  simp only [AuxNs3584, Pi.smul_apply, smul_eq_mul]
  rw [show c * x 0 - β * (c * x 1) = c * (x 0 - β * x 1) by ring, Valuation.map_mul,
    Valuation.map_mul]
  exact mul_lt_mul_iff_right₀ aux_sym_6589

omit [NumberField F] in
private theorem aux_eq_lem_385 {x : Fin 2 → F} (hx : x 1 ≠ 0) : x = x 1 • ![aux_sym_172 x, 1] := by
  ext j
  fin_cases j
  · simp only [aux_sym_172, Pi.smul_apply, smul_eq_mul]
    rw [eq_comm, mul_comm]
    exact div_mul_cancel₀ (x 0) hx
  · simp

end Field

theorem aux_lem_33355 : numberFieldFinrankDef_86 := by
  intro G G' hL hRoot h_step_21800 h_step_41544 h_step_7550 h_step_48224 g F _ _ hF h_step_33213 d f α β hd hf hβ hα0 hα
    h_step_54295 n hn
  classical
  have hG := hL.1
  obtain ⟨i, hi, P, aux_sym_8921, hP⟩ := h_step_41544 F d f β hd h_step_54295
  have hf' : numberFieldDef_44 (g + 10) f := ⟨hf.1.trans (by omega), fun e => (hf.2 e).mono (by omega)⟩
  have hβ' : ht β ≤ ((g + 10 : ℕ) : ℝ) := hβ.trans (by exact_mod_cast (by omega : g ≤ g + 10))
  obtain ⟨hPb, S, hS, h_step_54617⟩ := h_step_48224 (g + 10) F d f β i P (by omega) hf' hβ' (by omega) hP
  obtain ⟨E, hE⟩ : ∃ E, E = G (G (g + 10)) + G (g + 10) + G g + g + 1 +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1) := ⟨_, rfl⟩
  have hbound := aux_le_lem_2231 hL g
  rw [← hE] at hbound
  obtain ⟨N, rfl⟩ : ∃ N, n = N + i := ⟨n - i, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = k + G g := ⟨N - G g, by omega⟩
  have hk : 2 * (G g + E + 2) ≤ k := by omega
  obtain ⟨hsum, h_step_47766⟩ := h_step_7550 g F d f α hF hd hf hα0 hα (k + G g)
  set x := f.aux_decl_327 α (k + G g) with hx
  have hxk : (2 : ℝ) ^ k ≤ finrankDef_38 x := by simpa using h_step_47766 (by omega)
  have h_step_34892 : ((E * (k + G g + 1) : ℕ) : ℝ) < finrankDef_38 x :=
    lt_of_lt_of_le (by exact_mod_cast aux_lt_lem_1239 hk) hxk
  have h_step_29946 : (G g + g + 1) * (k + G g) + (G (g + 10) + G (G (g + 10)) +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1)) ≤ E * (k + G g + 1) := by
    rw [mul_add_one E (k + G g)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have h_step_8690 : ((G g + g + 1 : ℕ) : ℝ) * ((k + G g : ℕ) : ℝ) + (G (g + 10) + G (G (g + 10)) +
      (2 * ((G (g + 10) : ℝ) + 1) * G (g + 10) + 1)) ≤ ((E * (k + G g + 1) : ℕ) : ℝ) := by
    exact_mod_cast h_step_29946
  have hpos : 0 ≤ ((G g + g + 1 : ℕ) : ℝ) * ((k + G g : ℕ) : ℝ) := by positivity
  have hx1 : x 1 ≠ 0 := fun h => by
    rw [aux_eq_zero_lem_506 h] at h_step_34892
    have : (0 : ℝ) ≤ G (g + 10) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ G (G (g + 10)) := Nat.cast_nonneg _
    nlinarith
  set a := aux_sym_172 x
  have h_step_46259 : ht a = finrankDef_38 x := aux_lem_14880 F x hx1
  have hPa : P.eval a ≠ 0 := fun h => by
    have hle := hRoot F F P (G (g + 10)) (G (g + 10)) a hP.1.ne_zero hPb.1 hPb.2
      (by simpa [Polynomial.aeval_def] using h)
    have : (0 : ℝ) ≤ G (G (g + 10)) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ G (g + 10) := Nat.cast_nonneg _
    linarith
  have hg2 : g ≤ G (g + 10) := (by omega : g ≤ g + 10).trans (hG.aux_sym_117 (g + 10)).le
  have aux_sym_5102 := (h_step_33213 (G (g + 10)) P hg2 hPb hP.2.1 a hPa).1
  have h_step_13311 : (2 : ℝ) ≤ P.natDegree - 3 := by
    have : (5 : ℝ) ≤ P.natDegree := by exact_mod_cast aux_sym_8921
    linarith
  have h_step_47028 : 2 * finrankDef_38 x - G (G (g + 10)) ≤ aux_sym_6625 P a := by
    have := mul_le_mul_of_nonneg_right h_step_13311 ((aux_sym_6339 a).trans_eq h_step_46259)
    rw [h_step_46259] at aux_sym_5102
    linarith
  obtain ⟨T, hT, h_step_52567⟩ := h_step_21800 F (f.aux_decl_327 α) β (k + G g)
  obtain ⟨v, hva, aux_sym_10432, h_step_27483⟩ : ∃ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 ∧
      v.valuation F (P.eval a) < 1 ∧ v ∉ S ∪ T := by
    by_contra! hno
    have h1 := (le_of_poly_finset_lem_5 (S ∪ T) hno).trans (le_of_finset_lem_10 S T)
    have h_step_35014 : ((k + G g : ℕ) : ℝ) * (ht β + 1) ≤ ((k + G g : ℕ) : ℝ) * (g + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have : 0 ≤ 2 * ((G (g + 10) : ℝ) + 1) * G (g + 10) + 1 := by positivity
    push_cast at h_step_34892 h_step_8690 hT h_step_35014 hsum
    linarith
  rw [Finset.mem_union, not_or] at h_step_27483
  have hx' : x = x 1 • ![a, 1] := aux_eq_lem_385 hx1
  have hshift : ∀ s, f.aux_decl_327 α (k + G g + s) = x 1 ^ d ^ s • f.apply^[s] ![a, 1] := fun s => by
    rw [← aux_eq_lem_12403, ← hx']
    simp only [hx, aux_decl_327]
    rw [Nat.add_comm _ s, Function.iterate_add_apply]
  obtain ⟨h_step_31735, h_step_2197⟩ := h_step_54617 v h_step_27483.1 a hva aux_sym_10432
  refine ⟨v, by rw [hshift, aux_iff_lem_915 (pow_ne_zero _ hx1)]; exact h_step_31735, fun m hm aux_sym_8036 => ?_⟩
  rcases lt_or_ge m (k + G g) with hmN | hmN
  · exact h_step_52567 v h_step_27483.2 m hmN aux_sym_8036
  · obtain ⟨s, rfl⟩ : ∃ s, m = k + G g + s := ⟨m - (k + G g), by omega⟩
    rw [hshift, aux_iff_lem_915 (pow_ne_zero _ hx1)]
    exact h_step_2197 s (by omega)

end AuxNs3019.AuxNs1893
