module
public import Proofs.NumberField.NumberFieldPolyComplexLe7
public import Proofs.NumberField.NumberFieldPolyRingHom13
public import Proofs.NumberField.NumberFieldPolyLocalization2

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157 UniqueFactorizationMonoid

def auxDef_12395 (e H : ℕ) : ℕ := (e + 1) * auxDef_13592 e H ^ (e + 1) + auxDef_13592 e H ^ e

def auxDef_1296 (e H : ℕ) : ℕ :=
  (e + 2) * 2 * (2 * auxDef_12395 e H + 1) ^ e * auxDef_8712 e (auxDef_13592 e H) + 1

def auxDef_9626 (e H : ℕ) : ℕ := auxDef_13592 e H + auxDef_13592 (2 * e + 1) (auxDef_1296 e H)

def auxDef_5893 (e : ℕ) : ℕ := (2 * e + 1) * (2 * e + 1)

def auxDef_8460 (e H : ℕ) : ℕ := H + auxDef_13592 e H + auxDef_809 (2 * e + 1) (auxDef_9626 e H)

theorem aux_le_lem_8503 (e : ℕ) : e ≤ auxDef_5893 e :=
  (by omega : e ≤ 2 * e + 1).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem aux_le_lem_734 (e H : ℕ) : H ≤ auxDef_8460 e H := by
  unfold auxDef_8460
  omega

theorem computable_lem_668 : Primrec auxDef_5893 := by
  have h : Primrec fun e : ℕ => 2 * e + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)
  exact Primrec.nat_mul.comp h h

theorem computable_lem_334 : Primrec₂ auxDef_8460 := by
  have aux_sym_5406 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hK : Primrec fun p : ℕ × ℕ => auxDef_13592 p.1 p.2 := computable_lem_118
  have hE : Primrec fun p : ℕ × ℕ => 2 * p.1 + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 1)
  have hL : Primrec fun p : ℕ × ℕ => auxDef_12395 p.1 p.2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
      (aux_sym_5406.comp hK (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))) (aux_sym_5406.comp hK Primrec.fst)
  have hP : Primrec fun p : ℕ × ℕ => auxDef_1296 p.1 p.2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)) (Primrec.const 2))
      (aux_sym_5406.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hL) (Primrec.const 1))
        Primrec.fst)) (computable_lem_163.comp Primrec.fst hK)) (Primrec.const 1)
  have hQ : Primrec fun p : ℕ × ℕ => auxDef_9626 p.1 p.2 :=
    Primrec.nat_add.comp hK (computable_lem_118.comp hE hP)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd hK) (computable_lem_734.comp hE hQ)

private lemma poly_complex_eq_zero_lem_2 {p : ℚ[X]} (hp : p.Separable) :
    {z : ℂ | aeval z p = 0}.ncard = p.natDegree := by
  classical
  have hP0 : p.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hp.ne_zero
  have h_step_10179 : {z : ℂ | aeval z p = 0} = ↑(p.map (algebraMap ℚ ℂ)).roots.toFinset := by
    ext z
    simp [mem_roots hP0, eval_map_algebraMap]
  rw [h_step_10179, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hp.map),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]

private lemma of_poly_complex_lem_22 {f G : ℚ[X]} (hf : f.Separable) (hG : G ≠ 0)
    (h : ∀ z : ℂ, aeval z f = 0 → aeval z G = 0) : f ∣ G := by
  rw [← map_dvd_map' (algebraMap ℚ ℂ)]
  have aux_sym_706 : f.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hf.ne_zero
  have h_step_41509 : G.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hG
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots aux_sym_706 ?_
  rw [Multiset.le_iff_subset (nodup_roots hf.map)]
  intro z hz
  rw [mem_roots aux_sym_706, IsRoot, eval_map_algebraMap] at hz
  rw [mem_roots h_step_41509, IsRoot, eval_map_algebraMap]
  exact h z hz

private lemma aux_lem_17550 {a b : ℚ} {B : ℕ} (ha : ∃ z : ℤ, |z| ≤ B ∧ (z : ℚ) = a)
    (hb : ∃ z : ℤ, |z| ≤ B ∧ (z : ℚ) = b) : AuxNs1823 (C a * X - C b) 1 B := by
  obtain ⟨aux_sym_3384, hza, rfl⟩ := ha
  obtain ⟨aux_sym_10669, hzb, rfl⟩ := hb
  refine ⟨(natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    ((natDegree_C _).trans_le (Nat.zero_le _))), fun i => ?_⟩
  rcases i with _ | _ | i
  · exact ⟨-aux_sym_10669, by rwa [abs_neg], by simp only [coeff_sub, coeff_C_mul, coeff_C, coeff_X]; norm_num⟩
  · exact ⟨aux_sym_3384, hza, by simp only [coeff_sub, coeff_C_mul, coeff_C, coeff_X]; norm_num⟩
  · exact ⟨0, by simp, by simp only [coeff_sub, coeff_C_mul, coeff_C, coeff_X]; norm_num⟩

private lemma aux_lem_14595 : AuxNs1823 1 0 1 :=
  ⟨by simp, fun i => by rcases i with _ | i <;> [exact ⟨1, by simp, by simp⟩; exact ⟨0, by simp, by simp [coeff_one]⟩]⟩

private lemma card_multiset_of_poly_lem {L : ℚ → ℚ[X]} {B : ℕ} (s : Multiset ℚ) (h : ∀ l ∈ s, AuxNs1823 (L l) 1 B) :
    AuxNs1823 (s.map L).prod (Multiset.card s) ((2 * B + 1) ^ Multiset.card s) := by
  induction s using Multiset.induction_on with
  | empty => simpa using aux_lem_14595
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    refine ((h a (Multiset.mem_cons.2 (Or.inl rfl))).mul
      (ih fun l hl => h l (Multiset.mem_cons_of_mem hl))).mono (by omega) (Nat.mul_le_mul_right _ (by omega))

private lemma eval_le_of_poly_lem_9 {q : ℚ[X]} {e K : ℕ} (hq : AuxNs1823 q e K) {c l : ℚ}
    (ha : ∃ z : ℤ, |z| ≤ K ∧ (z : ℚ) = c * l) (hb : ∃ z : ℤ, |z| ≤ K ∧ (z : ℚ) = c) :
    ∃ z : ℤ, |z| ≤ ((e + 1) * K ^ (e + 1) : ℕ) ∧ (z : ℚ) = c ^ e * eval l q := by
  obtain ⟨a, ha, aux_sym_8854⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  choose w hw hwq using hq.2
  refine ⟨∑ i ∈ Finset.range (e + 1), w i * a ^ i * b ^ (e - i), ?_, ?_⟩
  · calc |∑ i ∈ Finset.range (e + 1), w i * a ^ i * b ^ (e - i)|
        ≤ ∑ i ∈ Finset.range (e + 1), |w i * a ^ i * b ^ (e - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (e + 1), (K : ℤ) ^ (e + 1) := Finset.sum_le_sum fun i hi => by
          have h_step_15621 : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [abs_mul, abs_mul, abs_pow, abs_pow, pow_succ', ← Nat.add_sub_cancel' h_step_15621, pow_add,
            Nat.add_sub_cancel_left, ← mul_assoc]
          gcongr
          exact hw i
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  · rw [eval_eq_sum_range' (n := e + 1) (Nat.lt_succ_of_le hq.1), Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hbe : (b : ℚ) ^ e = b ^ i * b ^ (e - i) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    rw [hwq i, aux_sym_8854, hbe]
    ring

theorem poly_ne_zero_lem_26 {f : ℚ[X]} {e H : ℕ} (hf : f.Separable) (hirr : 0 < aux_sym_3658 f)
    (hs : AuxNs2898 f e H) :
    ∃ p g G : ℚ[X], 1 ≤ p.natDegree ∧ p ∣ f ∧ g.Separable ∧ aux_sym_3658 g < aux_sym_3658 f ∧
      g.comp p = derivative p * G ∧ G ≠ 0 ∧ (∃ N : ℕ, g.comp p ∣ G ^ N) ∧ f ∣ G ∧
      AuxNs1823 p (auxDef_5893 e) (auxDef_8460 e H) ∧ AuxNs1823 g (auxDef_5893 e) (auxDef_8460 e H) ∧
      AuxNs1823 G (auxDef_5893 e) (auxDef_8460 e H) := by
  classical
  have aux_sym_706 : f ≠ 0 := hf.ne_zero
  have hfe : f.natDegree ≤ e := by
    obtain ⟨m, hm, -, hms⟩ := hs
    rw [← natDegree_C_mul (a := (m : ℚ)) (Nat.cast_pos.2 hm).ne']
    exact hms.1
  obtain ⟨p, hp⟩ := prod_multiset_X_sub_C_dvd f
  set f₁ : ℚ[X] := (f.roots.map fun a => X - C a).prod with hf₁
  obtain ⟨c₀, hc₀, hqs⟩ := poly_ne_zero_lem_16 aux_sym_706 hs (Dvd.intro_left f₁ hp.symm)
  set q : ℚ[X] := C c₀ * p with hq
  have hfq : f = f₁ * C c₀⁻¹ * q := by
    rw [hq, mul_assoc, ← mul_assoc (C c₀⁻¹), ← C_mul, inv_mul_cancel₀ hc₀, C_1, one_mul]
    exact hp
  have h_step_1301 : q.Separable := (hfq ▸ hf : (f₁ * C c₀⁻¹ * q).Separable).of_mul_right
  have h_step_49873 : ∀ r : ℚ, eval r q ≠ 0 := by
    intro r hr
    have hrf : r ∈ f.roots := by
      rw [mem_roots aux_sym_706, IsRoot, hfq, eval_mul, hr, mul_zero]
    have h1 : X - C r ∣ f₁ * C c₀⁻¹ :=
      dvd_mul_of_dvd_left (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hrf)) _
    have h3 : (X - C r) * (X - C r) ∣ f := hfq ▸ mul_dvd_mul h1 (dvd_iff_isRoot.2 hr)
    exact not_isUnit_X_sub_C r (hf.squarefree _ h3)
  have h_step_47145 : ∀ z : ℂ, aeval z (f₁ * C c₀⁻¹) = 0 → ∃ l ∈ f.roots, z = algebraMap ℚ ℂ l := by
    intro z hz
    rw [map_mul, aeval_C, mul_eq_zero, or_iff_left (by simpa using hc₀), hf₁, map_multiset_prod,
      Multiset.prod_eq_zero_iff, Multiset.map_map] at hz
    obtain ⟨l, hl, h_step_8231⟩ := Multiset.mem_map.1 hz
    exact ⟨l, hl, by simpa [sub_eq_zero] using h_step_8231⟩
  have h_step_5075 : aux_sym_3658 f = q.natDegree := by
    rw [aux_sym_3658, ← poly_complex_eq_zero_lem_2 h_step_1301]
    congr 1
    ext z
    constructor
    · rintro ⟨hz, h_step_50983⟩
      rw [hfq, map_mul, mul_eq_zero] at hz
      rcases hz with hz | hz
      · obtain ⟨l, -, rfl⟩ := h_step_47145 z hz
        exact absurd (by simp) (h_step_50983 l)
      · exact hz
    · intro hz
      have hz' : aeval z q = 0 := hz
      refine ⟨by rw [hfq, map_mul, hz', mul_zero], fun r hr => h_step_49873 r ?_⟩
      rw [← hr, ← eq_ratCast (algebraMap ℚ ℂ), aeval_algebraMap_apply_eq_algebraMap_eval] at hz'
      exact (algebraMap ℚ ℂ).injective (by simpa using hz')
  have h_step_32603 : 1 ≤ q.natDegree := by omega
  obtain ⟨χ, h_step_30991, hχs, h_step_56012, h_step_43608⟩ := poly_complex_ne_zero_lem_9 h_step_32603 hqs
  have aux_sym_8385 : ∀ l : ℚ, ∃ c : ℚ, l ∈ f.roots → c ≠ 0 ∧ AuxNs1823 (C c * (X - C l)) e (auxDef_13592 e H) := by
    intro l
    by_cases hl : l ∈ f.roots
    · obtain ⟨c, hc, hcs⟩ := poly_ne_zero_lem_16 aux_sym_706 hs (dvd_iff_isRoot.2 (isRoot_of_mem_roots hl))
      exact ⟨c, fun _ => ⟨hc, hcs⟩⟩
    · exact ⟨1, fun h => absurd h hl⟩
  choose c hc using aux_sym_8385
  set L : ℚ → ℚ[X] := fun l => C (c l ^ e) * X - C (c l ^ e * eval l q) with hL
  have h_step_3799 : ∀ l ∈ f.roots, AuxNs1823 (L l) 1 (auxDef_12395 e H) := by
    intro l hl
    obtain ⟨z₁, hz₁, h_step_44150⟩ := (hc l hl).2.2 1
    obtain ⟨z₀, hz₀, h_step_30378⟩ := (hc l hl).2.2 0
    have h₁ : (z₁ : ℚ) = c l := by rw [h_step_44150]; simp
    obtain ⟨w, hw, hwq⟩ := eval_le_of_poly_lem_9 hqs (c := c l) (l := l)
      ⟨-z₀, by rwa [abs_neg], by push_cast; rw [h_step_30378]; simp⟩ ⟨z₁, hz₁, h₁⟩
    refine aux_lem_17550 ⟨z₁ ^ e, ?_, by push_cast; rw [h₁]⟩ ⟨w, hw.trans ?_, hwq⟩
    · rw [abs_pow]
      refine (pow_le_pow_left₀ (abs_nonneg _) hz₁ e).trans ?_
      exact_mod_cast Nat.le_add_left _ _
    · exact_mod_cast Nat.le_add_right _ _
  have h_step_40175 : ∀ l ∈ f.roots, ∀ w : ℂ, aeval w (L l) = 0 ↔ w = algebraMap ℚ ℂ (eval l q) := by
    intro l hl w
    have h : aeval w (L l) = algebraMap ℚ ℂ (c l ^ e) * (w - algebraMap ℚ ℂ (eval l q)) := by
      simp only [hL, map_sub, map_mul, aeval_C, aeval_X]
      ring
    rw [h, mul_eq_zero, or_iff_right (by simp [(hc l hl).1]), sub_eq_zero]
  set a : ℚ[X] := X * (f.roots.map L).prod * χ with ha
  have aux_sym_10975 : AuxNs1823 a (2 * e + 1) (auxDef_1296 e H) := by
    have hcard : Multiset.card f.roots ≤ e := (card_roots' f).trans hfe
    have h1 := ((aux_lem_17550 (a := 1) (b := 0) (B := 1) ⟨1, by simp, by simp⟩ ⟨0, by simp, by simp⟩).mul
      ((card_multiset_of_poly_lem f.roots h_step_3799).mono hcard (Nat.pow_le_pow_right (by omega) hcard))).mul hχs
    simp only [map_one, one_mul, map_zero, sub_zero] at h1
    refine h1.mono (by omega) ?_
    unfold auxDef_1296
    exact Nat.le_succ_of_le (le_of_eq (by ring))
  have ha0 : a ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero X_ne_zero (Multiset.prod_ne_zero fun h => ?_)) h_step_30991
    obtain ⟨l, hl, h_step_17229⟩ := Multiset.mem_map.1 h
    have := (h_step_40175 l hl (algebraMap ℚ ℂ (eval l q) + 1)).1 (by rw [h_step_17229, map_zero])
    norm_num at this
  obtain ⟨c₁, hc₁, h_step_42555⟩ := poly_ne_zero_lem_16 ha0 (aux_sym_10975.of_poly_lem_202 (Nat.le_add_left _ _)) (radical_dvd_self (a := a))
  set g₀ : ℚ[X] := C c₁ * radical a with hg₀
  have h_step_42464 : g₀.Separable := by
    rw [hg₀, mul_comm]
    exact (PerfectField.separable_iff_squarefree.2 squarefree_radical).mul_unit (isUnit_C.2 (Ne.isUnit hc₁))
  have hga : ∀ w : ℂ, aeval w g₀ = 0 ↔ aeval w a = 0 := by
    intro w
    rw [hg₀, map_mul, aeval_C, mul_eq_zero, or_iff_right (by simpa using hc₁)]
    constructor
    · intro h
      obtain ⟨d, hd⟩ := radical_dvd_self (a := a)
      rw [hd, map_mul, h, zero_mul]
    · intro h
      obtain ⟨n, d, hd⟩ := exists_dvd_radical_self_pow ha0
      have : aeval w (radical a ^ n) = 0 := by rw [hd, map_mul, h, zero_mul]
      simp only [map_pow, pow_eq_zero_iff', ne_eq] at this
      exact this.1
  set P' : ℂ[X] := (derivative q).map (algebraMap ℚ ℂ) with hP'
  have h_step_53183 : derivative q ≠ 0 := fun h => by have := derivative_eq_zero.1 h; omega
  have h_step_52263 : P' ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 h_step_53183
  have h_step_7860 : aux_sym_3658 g₀ < aux_sym_3658 f := by
    rw [h_step_5075]
    calc aux_sym_3658 g₀ ≤ ((P'.roots.map fun z => aeval z q).toFinset : Set ℂ).ncard := by
          refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
          rintro w ⟨hw, hwq⟩
          rw [hga w, ha, map_mul, map_mul, mul_eq_zero, mul_eq_zero] at hw
          rw [Finset.mem_coe, Multiset.mem_toFinset]
          rcases hw with (hw | hw) | hw
          · exact absurd (by simp at hw; simp [hw]) (hwq 0)
          · rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at hw
            obtain ⟨l, hl, hl'⟩ := Multiset.mem_map.1 hw
            exact absurd (by rw [(h_step_40175 l hl w).1 hl']; simp) (hwq (eval l q))
          · obtain ⟨z, hz, rfl⟩ := h_step_56012 w hw
            refine Multiset.mem_map_of_mem _ ?_
            rw [mem_roots h_step_52263, IsRoot, hP', eval_map_algebraMap]
            exact hz
      _ ≤ P'.roots.card := by
          rw [Set.ncard_coe_finset]
          exact (Multiset.toFinset_card_le _).trans (Multiset.card_map _ _).le
      _ ≤ (derivative q).natDegree := (card_roots' _).trans natDegree_map_le
      _ < q.natDegree := natDegree_derivative_lt (by omega)
  have aux_sym_9539 : ∀ z : ℂ, aeval z (derivative q) = 0 → aeval (aeval z q) g₀ = 0 := fun z hz => by
    rw [hga, ha, map_mul, h_step_43608 z hz, mul_zero]
  obtain ⟨κ, G, hκ, hcomp, -, ⟨N, hN⟩, hgs, h_step_22058⟩ := poly_lt_of_complex_aeval_lem h_step_32603 h_step_42464 aux_sym_9539
    (hqs.mono (by omega : e ≤ 2 * e + 1) (Nat.le_add_right _ _)) (h_step_42555.mono le_rfl (Nat.le_add_left _ _))
  set g : ℚ[X] := C (κ : ℚ) * g₀ with hg
  have h_step_3636 : g.Separable := by
    rw [hg, mul_comm]
    exact h_step_42464.mul_unit (isUnit_C.2 (Ne.isUnit (Nat.cast_pos.2 hκ).ne'))
  have h_step_13593 : ∀ w : ℂ, aeval w g = 0 ↔ aeval w g₀ = 0 := fun w => by
    rw [hg, map_mul, aeval_C, mul_eq_zero, or_iff_right (by simpa using hκ.ne')]
  have h_step_46238 : aux_sym_3658 g = aux_sym_3658 g₀ := by
    simp only [aux_sym_3658, h_step_13593]
  have h_step_41509 : G ≠ 0 := by
    rintro rfl
    rw [mul_zero, comp_eq_zero_iff] at hcomp
    rcases hcomp with h | ⟨-, h⟩
    · exact h_step_3636.ne_zero h
    · have := congrArg natDegree h
      rw [natDegree_C] at this
      omega
  have hfG : f ∣ G := by
    refine of_poly_complex_lem_22 hf h_step_41509 fun z hz => ?_
    have h_step_5611 : aeval z (g.comp q) = 0 := by
      rw [aeval_comp, h_step_13593, hga, ha, map_mul, map_mul]
      rw [hfq, map_mul, mul_eq_zero] at hz
      rcases hz with hz | hz
      · obtain ⟨l, hl, rfl⟩ := h_step_47145 z hz
        refine mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
        rw [map_multiset_prod]
        refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨L l, Multiset.mem_map_of_mem _ hl, ?_⟩)
        exact (h_step_40175 l hl _).2 (aeval_algebraMap_apply_eq_algebraMap_eval _ _)
      · refine mul_eq_zero_of_left (mul_eq_zero_of_left ?_ _) _
        simp [hz]
    obtain ⟨d, hd⟩ := hN
    have h_step_27925 : aeval z G ^ N = 0 := by rw [← map_pow, hd, map_mul, h_step_5611, zero_mul]
    exact (pow_eq_zero_iff'.1 h_step_27925).1
  have aux_sym_8921 : 2 * e + 1 ≤ auxDef_5893 e := Nat.le_mul_of_pos_right _ (by omega)
  have hK : auxDef_809 (2 * e + 1) (auxDef_9626 e H) ≤ auxDef_8460 e H := Nat.le_add_left _ _
  refine ⟨q, g, G, h_step_32603, Dvd.intro_left _ hfq.symm, h_step_3636, h_step_46238 ▸ h_step_7860, hcomp, h_step_41509, ⟨N, hN⟩, hfG,
    hqs.mono (aux_le_lem_8503 e) ?_, hgs.mono aux_sym_8921 hK, h_step_22058.mono le_rfl hK⟩
  unfold auxDef_8460
  omega

end AuxNs3019
