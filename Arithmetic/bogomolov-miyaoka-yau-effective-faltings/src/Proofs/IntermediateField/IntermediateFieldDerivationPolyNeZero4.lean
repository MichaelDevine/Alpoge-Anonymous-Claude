import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly102
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs96.IntermediateFieldDerivationNs36

open AuxNs6291 Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section Ord

variable [AuxNs699 k K]

theorem ne_zero_of_alg_hom_lem_19 (hL : AuxNs2638) (Q : aux_sym_9762 k K) {f : K} {a : k} (ha : a ≠ 0)
    (h : Q.aux_decl_218 1 (f - algebraMap k K a)) : f ≠ 0 ∧ Q.aux_sym_61 f = 0 := by
  have aux_sym_706 : Q.aux_decl_218 0 f := by
    have h2 : f = (f - algebraMap k K a) + algebraMap k K a := by ring
    rw [h2]
    exact hL.aux_sym_3120 k K Q 0 _ _ (Q.aux_lem_27824 (by norm_num) h) (Q.aux_sym_1816 hL.fld_124 a)
  have aux_sym_8036 : f ≠ 0 := by
    intro hf
    rw [hf, zero_sub] at h
    have h3 := Q.aux_sym_7075 hL.aux_sym_7194 h
    rw [neg_neg] at h3
    exact ha (Q.eq_zero_of_alg_hom_lem_28 hL.fld_124 h3)
  refine ⟨aux_sym_8036, ?_⟩
  have h0 : 0 ≤ Q.aux_sym_61 f := (Q.aux_iff_lem_967 aux_sym_8036).mp aux_sym_706
  by_contra h1
  have h_step_48525 : Q.aux_decl_218 1 f := (Q.aux_iff_lem_967 aux_sym_8036).mpr (by omega)
  have h3 := Q.aux_sym_3675 hL.aux_sym_7194 hL.aux_sym_3120 h_step_48525 h
  rw [sub_sub_cancel] at h3
  exact ha (Q.eq_zero_of_alg_hom_lem_28 hL.fld_124 h3)

theorem aeval_lem_66 (hL : AuxNs2638) (Q : aux_sym_9762 k K) {x : K} (hx : Q.aux_decl_218 0 x) (p : k[X]) :
    Q.aux_decl_218 0 (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => simpa [aeval_C] using Q.aux_sym_1816 hL.fld_124 a
  | add p q hp hq => rw [map_add]; exact hL.aux_sym_3120 k K Q 0 _ _ hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    simpa using Q.aux_sym_1014 hL.aux_sym_7194 ih hx

theorem alg_hom_aeval_lem_6 (hL : AuxNs2638) (Q : aux_sym_9762 k K) {x : K} {c : k} (hx : Q.aux_decl_218 0 x)
    (ht : Q.aux_decl_218 1 (x - algebraMap k K c)) (q : k[X]) :
    Q.aux_decl_218 1 (aeval x q - algebraMap k K (q.eval c)) := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := c)
  have h2 : aeval x q - algebraMap k K (q.eval c) = (x - algebraMap k K c) * aeval x s := by
    have h3 := congrArg (aeval x) hs
    simpa [map_sub, aeval_C, aeval_X, map_mul] using h3
  rw [h2]
  simpa using Q.aux_sym_1014 hL.aux_sym_7194 ht (aeval_lem_66 hL Q hx s)

end Ord

def auxDef_6705 (x : K) (c : k) (r : K) : Prop :=
  ∃ p q : k[X], q.eval c ≠ 0 ∧ r = aeval x p / aeval x q

section aux_sym_8954

variable {x : K} {c : k}

theorem aeval_of_poly_lem_20 (p : k[X]) : auxDef_6705 x c (aeval x p) :=
  ⟨p, 1, by simp, by simp⟩

theorem of_poly_aeval_lem_7 (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) {r s : K} (hr : auxDef_6705 x c r) (hs : auxDef_6705 x c s) : auxDef_6705 x c (r + s) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨p', q', hq', rfl⟩ := hs
  refine ⟨p * q' + p' * q, q * q', by simp [eval_mul, hq, hq'], ?_⟩
  rw [div_add_div _ _ (hU q hq) (hU q' hq')]
  simp only [map_add, map_mul]
  ring

theorem aux_lem_30998 {r s : K} (hr : auxDef_6705 x c r) (hs : auxDef_6705 x c s) : auxDef_6705 x c (r * s) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨p', q', hq', rfl⟩ := hs
  refine ⟨p * p', q * q', by simp [eval_mul, hq, hq'], ?_⟩
  rw [div_mul_div_comm]
  simp [map_mul]

theorem sum_mem_of_poly_finset_lem_5 (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, auxDef_6705 x c (f i)) :
    auxDef_6705 x c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aeval_of_poly_lem_20 (x := x) (c := c) 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact of_poly_aeval_lem_7 hU (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem of_derivation_poly_lem_3 (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) (D : Derivation k K K) (hD : D x = 1) {r : K} (hr : auxDef_6705 x c r) :
    auxDef_6705 x c (D r) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  refine ⟨q * derivative p - p * derivative q, q ^ 2, by simp [eval_pow, hq], ?_⟩
  have h0 := hU q hq
  rw [Derivation.leibniz_div, D.map_aeval, D.map_aeval, hD]
  simp only [smul_eq_mul, mul_one, map_sub, map_mul, map_pow]
  field_simp

theorem aux_sym_37 (x : K) (c : k) {q : k[X]} (hq : q ≠ 0) :
    ∃ (m : ℕ) (q₁ : k[X]), q₁.eval c ≠ 0 ∧ aeval x q = (x - algebraMap k K c) ^ m * aeval x q₁ := by
  obtain ⟨q₁, h, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq c
  refine ⟨q.rootMultiplicity c, q₁, fun h0 => hn (dvd_iff_isRoot.mpr h0), ?_⟩
  conv_lhs => rw [h]
  simp [map_mul, map_pow, map_sub, aeval_X, aeval_C]

theorem aux_lem_32280 (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0)
    (aux_sym_9449 : x - algebraMap k K c ≠ 0) {r : K} (hr : r ∈ k⟮x⟯) :
    ∃ m : ℕ, auxDef_6705 x c ((x - algebraMap k K c) ^ m * r) := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k r).mp hr
  by_cases hq : aeval x q = 0
  · exact ⟨0, by simpa [hq] using aeval_of_poly_lem_20 (x := x) (c := c) 0⟩
  have aux_sym_2439 : q ≠ 0 := by rintro rfl; simp at hq
  obtain ⟨m, q₁, hq₁, he⟩ := aux_sym_37 x c aux_sym_2439
  refine ⟨m, p, q₁, hq₁, ?_⟩
  rw [he]
  have h1 := hU q₁ hq₁
  field_simp

end aux_sym_8954

section h_step_54191

variable [AuxNs699 k K] {x : K} {c : k}

theorem aeval_ne_zero_of_poly_alg_hom_lem (hL : AuxNs2638) (Q : aux_sym_9762 k K) (hx : Q.aux_decl_218 0 x)
    (ht : Q.aux_decl_218 1 (x - algebraMap k K c)) {q : k[X]} (hq : q.eval c ≠ 0) :
    aeval x q ≠ 0 ∧ Q.aux_sym_61 (aeval x q) = 0 :=
  ne_zero_of_alg_hom_lem_19 hL Q hq (alg_hom_aeval_lem_6 hL Q hx ht q)

theorem of_alg_hom_lem_185 (hL : AuxNs2638) (Q : aux_sym_9762 k K) (hx : Q.aux_decl_218 0 x)
    (ht : Q.aux_decl_218 1 (x - algebraMap k K c)) {r : K} (hr : auxDef_6705 x c r) : Q.aux_decl_218 0 r := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨h0, h_step_26621⟩ := aeval_ne_zero_of_poly_alg_hom_lem hL Q hx ht hq
  rw [div_eq_mul_inv]
  have hi : Q.aux_decl_218 0 (aeval x q)⁻¹ := Or.inr (by rw [Q.aux_eq_lem_15486 hL.aux_sym_7194 h0, h_step_26621]; simp)
  simpa using Q.aux_sym_1014 hL.aux_sym_7194 (aeval_lem_66 hL Q hx p) hi

theorem of_alg_hom_lem_83 (hL : AuxNs2638) (Q : aux_sym_9762 k K) (hx : Q.aux_decl_218 0 x)
    (ht : Q.aux_decl_218 1 (x - algebraMap k K c)) (aux_sym_9449 : x - algebraMap k K c ≠ 0) {r : K}
    (hr : r ∈ k⟮x⟯) (hr0 : Q.aux_decl_218 0 r) : auxDef_6705 x c r := by
  have he : 1 ≤ Q.aux_sym_61 (x - algebraMap k K c) := (Q.aux_iff_lem_967 aux_sym_9449).mp ht
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k r).mp hr
  by_cases hq : aeval x q = 0
  · simpa [hq] using aeval_of_poly_lem_20 (x := x) (c := c) 0
  by_cases hp : aeval x p = 0
  · simpa [hp] using aeval_of_poly_lem_20 (x := x) (c := c) 0
  have aux_sym_2439 : q ≠ 0 := by rintro rfl; simp at hq
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨m, q₁, hq₁, h_step_12378⟩ := aux_sym_37 x c aux_sym_2439
  obtain ⟨m', p₁, hp₁, hpe⟩ := aux_sym_37 x c hp0
  obtain ⟨h_step_43705, h_step_554⟩ := aeval_ne_zero_of_poly_alg_hom_lem hL Q hx ht hq₁
  obtain ⟨h_step_28475, hp₁o⟩ := aeval_ne_zero_of_poly_alg_hom_lem hL Q hx ht hp₁
  by_cases hmm : m ≤ m'
  · refine ⟨(X - C c) ^ (m' - m) * p₁, q₁, hq₁, ?_⟩
    rw [h_step_12378, hpe, map_mul, map_pow, map_sub, aeval_X, aeval_C]
    have aux_sym_5406 : (x - algebraMap k K c) ^ m' =
        (x - algebraMap k K c) ^ m * (x - algebraMap k K c) ^ (m' - m) := by
      rw [← pow_add]; congr 1; omega
    rw [aux_sym_5406]
    field_simp
  · exfalso
    have aux_sym_8036 : aeval x p / aeval x q ≠ 0 := div_ne_zero hp hq
    have h1 := (Q.aux_iff_lem_967 aux_sym_8036).mp hr0
    rw [Q.aux_eq_lem_10546 hL.aux_sym_7194 hp hq, hpe, h_step_12378, hL.aux_sym_7194 k K Q _ _ (pow_ne_zero _ aux_sym_9449) h_step_28475,
      hL.aux_sym_7194 k K Q _ _ (pow_ne_zero _ aux_sym_9449) h_step_43705, Q.aux_lem_108 hL.aux_sym_7194 aux_sym_9449,
      Q.aux_lem_108 hL.aux_sym_7194 aux_sym_9449, hp₁o, h_step_554] at h1
    have h2 : (m' : ℤ) + 1 ≤ m := by omega
    nlinarith

end h_step_54191

theorem aux_lem_29044 [AuxNs699 k K] (hL : AuxNs2638) (X : Frame k K) (Q : aux_sym_9762 k K) {h : K}
    (hh : h ≠ 0) {m : ℕ} (hm : Q.aux_sym_61 h = m + 1) : X.D h ≠ 0 ∧ Q.aux_sym_61 (X.D h) = m - X.K Q := by
  have : CharZero k := AuxNs699.fld_2218 (F := K)
  set z := Q.aux_sym_350 with h_step_4499
  have hz : Q.aux_sym_61 z = 1 := Q.aux_eq_lem_12895 hL.fld_1474
  have h_step_18726 : z ≠ 0 := Q.aux_ne_zero_lem_266 hL.fld_1474
  have hnc : ∀ c : k, z ≠ algebraMap k K c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, Q.aux_sym_210] at hz; exact absurd hz (by norm_num)
    · rw [hc, hL.fld_124 k K Q c h0] at hz; exact absurd hz (by norm_num)
  obtain ⟨aux_sym_1382, hDz⟩ := hL.aux_sym_4124 k K z hnc
  have aux_sym_9857 := hL.fld_949 k K aux_sym_1382 X.D z hDz
  obtain ⟨h_step_31955, h_step_47719⟩ := X.aux_ne_zero_lem_1183 hL.fld_124 hL.aux_sym_4124 hL.fld_949 hL.fld_1197 Q hz
  have h_step_1592 : ∀ f ∈ Q.R, aux_sym_1382 f ∈ Q.R := by
    have hE := hL.fld_264 k K Q z (aux_sym_1382.restrictScalars ℤ) 0 hz (by intro c; simp)
    have h1 : (aux_sym_1382.restrictScalars ℤ) z ∈ Q.R := by
      rw [Derivation.restrictScalars_apply, hDz]; exact Q.R.one_mem
    intro f hf
    exact hE.1.mpr h1 f hf
  set w := h / z ^ (m + 1) with h_step_21501
  have h_step_2415 : z ^ (m + 1) ≠ 0 := pow_ne_zero _ h_step_18726
  have hw0 : w ≠ 0 := div_ne_zero hh h_step_2415
  have hwo : Q.aux_sym_61 w = 0 := by
    rw [h_step_21501, Q.aux_eq_lem_10546 hL.aux_sym_7194 hh h_step_2415, Q.aux_lem_108 hL.aux_sym_7194 h_step_18726, hm, hz]; push_cast; ring
  have h_step_25227 : w ∈ Q.R := (hL.aux_sym_1768 k K Q w).mpr (Or.inr hwo.ge)
  have h_step_10580 : Q.aux_decl_218 0 (aux_sym_1382 w) := (hL.aux_sym_1768 k K Q _).mp (h_step_1592 w h_step_25227)
  have h_step_21191 : h = z ^ (m + 1) * w := by rw [h_step_21501]; field_simp
  set v := Q.val w with h_step_46596
  have hv1 : Q.aux_decl_218 1 (w - algebraMap k K v) := Q.aux_sym_1310 hL.aux_sym_7926 (Or.inr hwo.ge)
  have aux_sym_10642 : v ≠ 0 := by
    intro aux_sym_6589
    rw [aux_sym_6589, map_zero, sub_zero] at hv1
    have h2 := (Q.aux_iff_lem_967 hw0).mp hv1
    omega
  set u := ((m + 1 : ℕ) : K) * w + z * aux_sym_1382 w with h_step_37092
  have h_step_39989 : aux_sym_1382 h = z ^ m * u := by
    rw [h_step_21191, Derivation.leibniz, Derivation.leibniz_pow, hDz, h_step_37092]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
    push_cast
    ring
  have hu : Q.aux_decl_218 1 (u - algebraMap k K (((m + 1 : ℕ) : k) * v)) := by
    have h2 : u - algebraMap k K (((m + 1 : ℕ) : k) * v) =
        algebraMap k K ((m + 1 : ℕ) : k) * (w - algebraMap k K v) + z * aux_sym_1382 w := by
      rw [h_step_37092, map_mul, map_natCast]; ring
    rw [h2]
    refine hL.aux_sym_3120 k K Q 1 _ _ ?_ ?_
    · simpa using Q.aux_sym_1014 hL.aux_sym_7194 (Q.aux_sym_1816 hL.fld_124 ((m + 1 : ℕ) : k)) hv1
    · simpa using Q.aux_sym_1014 hL.aux_sym_7194 (Or.inr hz.ge : Q.aux_decl_218 1 z) h_step_10580
  obtain ⟨hu0, huo⟩ := ne_zero_of_alg_hom_lem_19 hL Q
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) aux_sym_10642) hu
  have h_step_22194 : X.D h = X.D z * (z ^ m * u) := by
    have h3 := congrArg (fun D' : Derivation k K K => D' h) aux_sym_9857
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    rw [h3, h_step_39989]
  have h_step_9658 : z ^ m ≠ 0 := pow_ne_zero _ h_step_18726
  refine ⟨?_, ?_⟩
  · rw [h_step_22194]; exact mul_ne_zero h_step_31955 (mul_ne_zero h_step_9658 hu0)
  · rw [h_step_22194, hL.aux_sym_7194 k K Q _ _ h_step_31955 (mul_ne_zero h_step_9658 hu0), hL.aux_sym_7194 k K Q _ _ h_step_9658 hu0,
      Q.aux_lem_108 hL.aux_sym_7194 h_step_18726, hz, huo, h_step_47719]
    ring

end aux_sym_5167.AuxNs6225.AuxNs96.IntermediateFieldDerivationNs36

namespace aux_sym_5167.AuxNs6225.AuxNs96

open AuxNs6291 Polynomial IntermediateField IntermediateFieldDerivationNs36

theorem aux_lem_1397 : auxDef_6494 := by
  intro hL h_step_14152 k K _ _ _ _ X Q n e a hx h_step_26873 hreg
  obtain ⟨hnc, -, hK⟩ := h_step_14152 k K X Q
  set c := Q.val X.x with hc
  set t := X.x - algebraMap k K c with h_step_40009
  have aux_sym_799 : Q.aux_decl_218 1 t := Q.aux_sym_1310 hL.aux_sym_7926 hx
  have aux_sym_9449 : t ≠ 0 := sub_ne_zero.mpr (hnc c)
  have he1 : 1 ≤ Q.aux_sym_61 t := (Q.aux_iff_lem_967 aux_sym_9449).mp aux_sym_799
  have h_step_31141 : X.K Q = Q.aux_sym_61 t - 1 := by
    have h1 : (1 : k) • X.x + algebraMap k K (-c) = t := by
      rw [one_smul, map_neg, ← sub_eq_add_neg]
    have h2 := hK 1 (-c) one_ne_zero (by rw [h1]; omega)
    rwa [h1] at h2
  obtain ⟨E, hE⟩ : ∃ E : ℕ, Q.aux_sym_61 t = E := ⟨(Q.aux_sym_61 t).toNat, by omega⟩
  suffices aux_sym_4735 : E = 1 by rw [h_step_31141, hE, aux_sym_4735]; norm_num
  by_contra aux_sym_4735
  have hU : ∀ q : k[X], q.eval c ≠ 0 → aeval X.x q ≠ 0 := fun q hq =>
    (aeval_ne_zero_of_poly_alg_hom_lem hL Q hx aux_sym_799 hq).1
  let M : K → Prop := fun h => ∃ r : Fin n → K, (∀ j, auxDef_6705 X.x c (r j)) ∧ h = ∑ j, r j * e j
  have h_step_7053 : ∀ h, M h → Q.aux_decl_218 0 h := by
    rintro h ⟨r, hr, rfl⟩
    refine Q.sum_mem_of_finset_lem_38 hL.aux_sym_3120 _ 0 _ fun j _ => ?_
    simpa using Q.aux_sym_1014 hL.aux_sym_7194 (of_alg_hom_lem_185 hL Q hx aux_sym_799 (hr j)) (hreg j).1
  have ha : ∀ j l, auxDef_6705 X.x c (a j l : K) := fun j l =>
    of_alg_hom_lem_83 hL Q hx aux_sym_799 aux_sym_9449 (a j l).2 ((hreg j).2.2 l)
  have h_step_38491 : ∀ h, M h → M (X.D h) := by
    rintro h ⟨r, hr, rfl⟩
    refine ⟨fun l => X.D (r l) + ∑ j, r j * (a j l : K), fun l => of_poly_aeval_lem_7 hU
      (of_derivation_poly_lem_3 hU X.D X.hD (hr l)) (sum_mem_of_poly_finset_lem_5 hU _ _ fun j _ => aux_lem_30998 (hr j) (ha j l)), ?_⟩
    rw [map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, (hreg _).2.1, IntermediateField.smul_def,
      Finset.mul_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm, Finset.sum_comm (f := fun x i => r i * (a i x : K) * e x)]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hz := Q.aux_eq_lem_12895 hL.fld_1474
  have h_step_18726 := Q.aux_ne_zero_lem_266 hL.fld_1474
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (h_step_26873 ▸ Submodule.mem_top (x := Q.aux_sym_350))
  choose m hm using fun j => aux_lem_32280 hU aux_sym_9449 (b j).2
  let N := ∑ j, m j
  have hmN : ∀ j, m j ≤ N := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have aux_sym_7333 : M (t ^ N * Q.aux_sym_350) := by
    refine ⟨fun j => t ^ N * (b j : K), fun j => ?_, ?_⟩
    · have h1 : t ^ N * (b j : K) = t ^ (N - m j) * (t ^ m j * b j) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hmN j)]
      show auxDef_6705 X.x c (t ^ N * (b j : K))
      rw [h1]
      refine aux_lem_30998 ?_ (hm j)
      have h2 := aeval_of_poly_lem_20 (x := X.x) (c := c) ((Polynomial.X - C c) ^ (N - m j))
      rwa [map_pow, map_sub, aeval_X, aeval_C] at h2
    · rw [← hb, Finset.mul_sum]
      simp only [IntermediateField.smul_def, smul_eq_mul, mul_assoc]
  have hdesc : ∀ j : ℕ, ∀ h, M h → h ≠ 0 → Q.aux_sym_61 h = 1 + j * E → False := by
    intro j
    induction j with
    | zero =>
      intro h hM hh ho
      obtain ⟨hD0, h_step_43265⟩ := aux_lem_29044 hL X Q hh (m := 0) (by rw [ho]; simp)
      have h1 := (Q.aux_iff_lem_967 hD0).mp (h_step_7053 _ (h_step_38491 h hM))
      rw [h_step_43265, h_step_31141, hE] at h1
      push_cast at h1
      omega
    | succ j ih =>
      intro h hM hh ho
      obtain ⟨hD0, h_step_43265⟩ := aux_lem_29044 hL X Q hh (m := (j + 1) * E) (by rw [ho]; push_cast; ring)
      exact ih _ (h_step_38491 h hM) hD0 (by rw [h_step_43265, h_step_31141, hE]; push_cast; ring)
  have aux_sym_8602 : t ^ N * Q.aux_sym_350 ≠ 0 := mul_ne_zero (pow_ne_zero _ aux_sym_9449) h_step_18726
  exact hdesc N _ aux_sym_7333 aux_sym_8602 (by
    rw [hL.aux_sym_7194 k K Q _ _ (pow_ne_zero _ aux_sym_9449) h_step_18726, Q.aux_lem_108 hL.aux_sym_7194 aux_sym_9449, hE, hz]; ring)

end aux_sym_5167.AuxNs6225.AuxNs96
