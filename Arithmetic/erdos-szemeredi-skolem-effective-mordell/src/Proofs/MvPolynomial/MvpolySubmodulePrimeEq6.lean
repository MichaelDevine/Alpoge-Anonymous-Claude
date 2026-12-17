module
public import Proofs.MvPolynomial.MvpolyAlgHomPrime4
public import Proofs.WittVector.WittMvpolySubmodule68

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {h_step_5712 : ι' → ℕ} {K : Type} [CommRing K]

theorem sum_eq_lem_382 (ω : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * aux_sym_3308 p v) := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem aux_le_lem_3799 {ν ω ω' : ι → ℝ} (hν : ∀ l, 0 ≤ ν l) (h : ∀ l, ν l = 0 → ω l ≤ ω' l)
    {a : aux_sym_87 dep} (ha : aux_sym_377 p ν a = 0) : aux_sym_377 p ω a ≤ aux_sym_377 p ω' a := by
  rw [sum_eq_lem_382] at ha
  rw [sum_eq_lem_382, sum_eq_lem_382]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (Nat.cast_nonneg (a v)) (mul_nonneg (hν v.1.1) (aux_lt_lem_377 (p := p) v).le)).1 ha
  refine Finset.sum_le_sum fun v aux_sym_6589 => ?_
  have hav : (0 : ℝ) < a v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 aux_sym_6589))
  have h0 : ν v.1.1 = 0 := by
    rcases mul_eq_zero.1 (hz v aux_sym_6589) with h1 | h1
    · exact absurd h1 hav.ne'
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 (aux_lt_lem_377 (p := p) v).ne'
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _ h0) (aux_lt_lem_377 (p := p) v).le) hav.le

theorem aux_eq_lem_10632 (c : ℝ) (ω : ι → ℝ) (a : aux_sym_87 dep) : aux_sym_377 p (fun l => c * ω l) a = c * aux_sym_377 p ω a := by
  rw [sum_eq_lem_382, sum_eq_lem_382, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem aux_mem_lem_916 {ω : ι → ℝ} {v : aux_sym_384 dep} {γ : ℝ} (h : ω v.1.1 * aux_sym_3308 p v ≤ γ) :
    (X v : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω γ :=
  aux_sym_6919.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, aux_sym_377, Finsupp.weight_single, one_smul]
    exact h

theorem aux_mem_lem_1762 {ω : ι → ℝ} {v : aux_sym_384 dep} {γ : ℝ} (h : γ ≤ ω v.1.1 * aux_sym_3308 p v) :
    (X v : AuxStruct4 K dep) ∈ submoduleDef_52 p dep K ω γ :=
  aux_iff_lem_1923.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, aux_sym_377, Finsupp.weight_single, one_smul]
    exact h

theorem aeval_mem_lem_6 {ω : ι → ℝ} {ω' : ι' → ℝ} {g : aux_sym_384 dep → AuxStruct4 K h_step_5712}
    (hg : ∀ v, g v ∈ submoduleDef_45 p h_step_5712 K ω' (ω v.1.1 * aux_sym_3308 p v)) {Q : AuxStruct4 K dep} {γ : ℝ}
    (hQ : Q ∈ submoduleDef_45 p dep K ω γ) : aeval g Q ∈ submoduleDef_45 p h_step_5712 K ω' γ := by
  classical
  have aux_sym_8200 : ∀ (a : aux_sym_87 dep) (s : Finset (aux_sym_384 dep)),
      ∏ v ∈ s, g v ^ a v ∈ submoduleDef_45 p h_step_5712 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * aux_sym_3308 p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p h_step_5712 K ω' 0)) 0
    | insert v s aux_sym_6589 ih =>
      rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
      exact aux_sym_3570 (aux_mem_lem_1507 (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (aux_sym_6919.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (aux_sym_6919.1 (aux_sym_8200 a a.support) b hb).trans
    ((sum_eq_lem_382 ω a).symm.trans_le (aux_sym_6919.1 hQ a ha))

theorem aeval_mem_lem_3 {ω : ι → ℝ} {ω' : ι' → ℝ} {g : aux_sym_384 dep → AuxStruct4 K h_step_5712}
    (hg : ∀ v, g v ∈ submoduleDef_52 p h_step_5712 K ω' (ω v.1.1 * aux_sym_3308 p v)) {Q : AuxStruct4 K dep} {γ : ℝ}
    (hQ : Q ∈ submoduleDef_52 p dep K ω γ) : aeval g Q ∈ submoduleDef_52 p h_step_5712 K ω' γ := by
  classical
  have aux_sym_8200 : ∀ (a : aux_sym_87 dep) (s : Finset (aux_sym_384 dep)),
      ∏ v ∈ s, g v ^ a v ∈ submoduleDef_52 p h_step_5712 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * aux_sym_3308 p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using aux_mem_lem_123 (Submodule.zero_mem (submoduleDef_52 p h_step_5712 K ω' 0)) 0
    | insert v s aux_sym_6589 ih =>
      rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
      exact aux_mem_lem_766 (aux_mem_lem_123 (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (aux_iff_lem_1923.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (aux_iff_lem_1923.1 hQ a ha).trans
    ((sum_eq_lem_382 ω a).trans_le (aux_iff_lem_1923.1 (aux_sym_8200 a a.support) b hb))

theorem eq_of_option_lem_19 {n : ℕ} (ω : Option (Fin 3) → ℝ) (a : aux_sym_87 fun _ : Option (Fin 3) => n) :
    aux_sym_377 p ω a = ω none * ((aux_sym_8248 p a none : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 0) * ((aux_sym_8248 p a (some 0) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 1) * ((aux_sym_8248 p a (some 1) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 2) * ((aux_sym_8248 p a (some 2) : ℝ) * p / (p : ℝ) ^ n) := by
  rw [sum_eq_lem_677, Fintype.sum_option, Fin.sum_univ_three]
  ring

end Degrees

section Relation

def auxDef_1926 (d R : ℕ) : auxDef_7383 R → ℕ := fun l =>
  if l = Sum.inl 2 then d else if l = Sum.inl 0 ∨ l = Sum.inl 1 then 1 else 0

def aux_sym_9376 (R : ℕ) : auxDef_7383 R → ℕ := fun l =>
  if l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 then 0 else 1

theorem aux_sym_1483 {R : ℕ} {l : auxDef_7383 R} (h : (aux_sym_9376 R l : ℝ) = 0) :
    l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 := by
  by_contra hc
  simp only [aux_sym_9376, if_neg hc] at h
  norm_num at h

theorem of_mvpoly_lem_265 {R c e : ℕ} (w : auxDef_7383 R → ℕ)
    (hxy : ∀ i, w (auxDef_2752 R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) : IsWeightedHomogeneous w (rename (auxDef_2752 R) F) e := by
  classical
  have hinj : Function.Injective (auxDef_2752 R) := fun i j h => by
    simp only [auxDef_2752, Sum.inl.injEq, Fin.castSucc_inj] at h
    exact h
  intro b hb
  have hb' : b ∈ (rename (auxDef_2752 R) F).support := mem_support_iff.2 hb
  rw [support_rename_of_injective hinj, Finset.mem_image] at hb'
  obtain ⟨a, ha, rfl⟩ := hb'
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun b => zero_smul ℕ (w b)) (fun b m₁ m₂ => add_smul m₁ m₂ (w b)),
    ← hF (mem_support_iff.1 ha), Finsupp.weight_apply]
  exact Finsupp.sum_congr fun i _ => by rw [hxy i]

theorem of_mvpoly_lem_244 {R c e : ℕ} (w : auxDef_7383 R → ℕ) (hm : w (Sum.inl 2) = e)
    (hxy : ∀ i, w (auxDef_2752 R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) :
    IsWeightedHomogeneous w (mvpolyDef_196 F R (Sum.inl 0)) e := by
  have h0 : mvpolyDef_196 F R (Sum.inl 0) = X (Sum.inl 2) - rename (auxDef_2752 R) F := rfl
  rw [h0]
  have hX : IsWeightedHomogeneous w (X (Sum.inl 2) : MvPolynomial (auxDef_7383 R) ℤ) e := by
    rw [← hm]
    exact isWeightedHomogeneous_X ℤ w _
  exact hX.sub (of_mvpoly_lem_265 w hxy hF)

theorem eq_zero_of_mvpoly_prime_lem_2 {p : ℕ} [Fact p.Prime] {n d R j : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hj : j < n) {a : aux_sym_87 fun _ : auxDef_7383 R => n}
    (ha : a ∈ ((mvpolyPrimeAevalDef_18 p n R F (Sum.inl 0)).coeff j).support) :
    aux_sym_377 p (fun l => (auxDef_1926 d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
      aux_sym_377 p (fun l => (aux_sym_9376 R l : ℝ)) a = 0 := by
  have hx : ∀ i, auxDef_1926 d R (auxDef_2752 R i) = 1 := by
    intro i
    fin_cases i <;> simp [auxDef_1926, auxDef_2752]
  have hx0 : ∀ i, aux_sym_9376 R (auxDef_2752 R i) = 0 := by
    intro i
    fin_cases i <;> simp [aux_sym_9376, auxDef_2752]
  have hF0 : IsWeightedHomogeneous (fun _ => (0 : ℕ)) F 0 := fun b _ => by
    simp [Finsupp.weight_apply, Finsupp.sum]
  have h1 := aux_lem_31842 p (auxDef_7383 R) (auxDef_1926 d R) n d j (mvpolyDef_196 F R (Sum.inl 0))
    (of_mvpoly_lem_244 (auxDef_1926 d R) (by simp [auxDef_1926]) hx hF) hj
  have h2 := aux_lem_31842 p (auxDef_7383 R) (aux_sym_9376 R) n 0 j (mvpolyDef_196 F R (Sum.inl 0))
    (of_mvpoly_lem_244 (aux_sym_9376 R) (by simp [aux_sym_9376]) hx0 hF0) hj
  refine ⟨aux_iff_lem_956.1 h1 a ha, ?_⟩
  have := aux_iff_lem_956.1 h2 a ha
  simpa using this

end Relation

theorem aux_lem_22258 : mvpolyPrimeOptionDef_4 := by
  classical
  intro p _ n d t R F Q E lam s M τ hd hF aux_sym_6910 hM h_step_2274 h_step_41015 h_step_43447 hQ
  obtain ⟨h_step_21099, hg⟩ := Submodule.mem_inf.1 hQ
  obtain ⟨hE, aux_sym_6613⟩ := Submodule.mem_inf.1 h_step_21099
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hw0, hw1, aux_sym_5848, h_step_26305⟩ : optionDef_80 d none = d ∧ optionDef_80 d (some 0) = 1 ∧ optionDef_80 d (some 1) = 1 ∧
      optionDef_80 d (some 2) = d := by simp [optionDef_80]
  obtain ⟨hm0, hm1, aux_sym_3668, aux_sym_1236⟩ : optionDef_31 none = 1 ∧ optionDef_31 (some 0) = 0 ∧ optionDef_31 (some 1) = 0 ∧
      optionDef_31 (some 2) = 1 := by simp [optionDef_31]
  obtain ⟨hg0, hg1, hg2, hg3⟩ : optionDef_119 none = 1 ∧ optionDef_119 (some 0) = 0 ∧ optionDef_119 (some 1) = 0 ∧
      optionDef_119 (some 2) = 0 := by simp [optionDef_119]
  have hr0 : (auxDef_1926 d R (Sum.inl 0) : ℝ) = 1 := by simp [auxDef_1926]
  have hr1 : (auxDef_1926 d R (Sum.inl 1) : ℝ) = 1 := by simp [auxDef_1926]
  have aux_sym_4352 : (auxDef_1926 d R (Sum.inl 2) : ℝ) = d := by simp [auxDef_1926]
  have h_step_12352 : ∀ l, (0 : ℝ) ≤ aux_sym_9376 R l := fun l => Nat.cast_nonneg _
  have hx0 : auxDef_14028 R 0 = Sum.inl 0 := rfl
  have hx1 : auxDef_14028 R 1 = Sum.inl 1 := rfl
  have hx2 : auxDef_14028 R 2 = Sum.inl 2 := rfl
  have h_step_16576 : ∀ a ∈ Q.support, ∃ aux_sym_6854 aux_sym_8380 T1 aux_sym_1183 : ℝ, 0 ≤ aux_sym_6854 ∧ 0 ≤ aux_sym_8380 ∧ 0 ≤ T1 ∧ 0 ≤ aux_sym_1183 ∧
      E = d * aux_sym_6854 + aux_sym_8380 + T1 + d * aux_sym_1183 ∧ (t : ℝ) ≤ aux_sym_6854 + aux_sym_1183 ∧ aux_sym_6854 < 1 ∧
      ∀ ω : Option (Fin 3) → ℝ, aux_sym_377 p ω a = ω none * aux_sym_6854 + ω (some 0) * aux_sym_8380 + ω (some 1) * T1 + ω (some 2) * aux_sym_1183 := by
    intro a ha
    have hT : ∀ ω : Option (Fin 3) → ℝ, _ := fun ω => eq_of_option_lem_19 (p := p) ω a
    have h1 := aux_iff_lem_956.1 hE a ha
    have h2 := aux_iff_lem_1923.1 aux_sym_6613 a ha
    have h3 := aux_iff_lem_1151.1 hg a ha
    rw [hT, hw0, hw1, aux_sym_5848, h_step_26305] at h1
    rw [hT, hm0, hm1, aux_sym_3668, aux_sym_1236] at h2
    rw [hT, hg0, hg1, hg2, hg3] at h3
    refine ⟨_, _, _, _, by positivity, by positivity, by positivity, by positivity, by linarith, by linarith,
      by linarith, hT⟩
  have hrel : ∀ (j : ℕ) (hj : j < n) (a : aux_sym_87 fun _ : auxDef_7383 R => n),
      a ∈ ((mvpolyPrimeAevalDef_18 p n R F (Sum.inl 0)).coeff j).support →
      aux_sym_377 p (fun l => (auxDef_1926 d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
        aux_sym_377 p (fun l => (aux_sym_9376 R l : ℝ)) a = 0 :=
    fun j hj a ha => eq_zero_of_mvpoly_prime_lem_2 hF hj ha
  rw [mvpolyAlgHomPrimeDef_2]
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  ·
    refine aeval_mem_lem_6 (ω := optionDef_80 d) ?_ (aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 hE a ha).le)
    rintro ⟨⟨_ | i, j⟩, hj⟩
    · refine aux_sym_6919.2 fun a ha => ?_
      obtain ⟨h1, h2⟩ := hrel j hj a ha
      have hle := aux_le_lem_3799 (ω := 1) (ω' := fun l => (auxDef_1926 d R l : ℝ)) h_step_12352
        (fun l hl => by
          rcases aux_sym_1483 hl with rfl | rfl | rfl
          · rw [hr0]; rfl
          · rw [hr1]; rfl
          · rw [aux_sym_4352]; exact hd') h2
      rw [h1] at hle
      refine hle.trans (le_of_eq ?_)
      show (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = optionDef_80 d none * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
      rw [hw0]
      ring
    · refine aux_mem_lem_916 (mul_le_mul_of_nonneg_right ?_ (aux_lt_lem_377 _).le)
      show (1 : ℝ) ≤ optionDef_80 d (some i)
      have a2 : (1 : ℝ) ≤ optionDef_80 d (some 2) := by rw [h_step_26305]; exact hd'
      fin_cases i <;> first | exact hw1.ge | exact aux_sym_5848.ge | exact a2
  ·
    refine aeval_mem_lem_6 (ω := fun l => (1 + s) * lam * optionDef_80 d l - lam * ((1 + s) * d - M) * optionDef_31 l +
      lam * ((1 + s) * d - M) * optionDef_119 l) ?_ (aux_sym_6919.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine aux_sym_6919.2 fun a ha => ?_
        obtain ⟨h1, h2⟩ := hrel j hj a ha
        have hle := aux_le_lem_3799 (ω := τ) (ω' := fun l => (1 + s) * lam * (auxDef_1926 d R l : ℝ)) h_step_12352
          (fun l hl => by
            rcases aux_sym_1483 hl with rfl | rfl | rfl
            · rw [hr0, mul_one]; exact h_step_2274
            · rw [hr1, mul_one]; exact h_step_41015
            · rw [aux_sym_4352]; nlinarith) h2
        rw [aux_eq_lem_10632, h1] at hle
        refine hle.trans (le_of_eq ?_)
        show (1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
          ((1 + s) * lam * optionDef_80 d none - lam * ((1 + s) * d - M) * optionDef_31 none +
            lam * ((1 + s) * d - M) * optionDef_119 none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        rw [hw0, hm0, hg0]
        ring
      · refine aux_mem_lem_916 (mul_le_mul_of_nonneg_right ?_ (aux_lt_lem_377 _).le)
        show τ (auxDef_14028 R i) ≤ (1 + s) * lam * optionDef_80 d (some i) - lam * ((1 + s) * d - M) * optionDef_31 (some i) +
            lam * ((1 + s) * d - M) * optionDef_119 (some i)
        have aux_sym_3389 : τ (auxDef_14028 R 0) ≤ (1 + s) * lam * optionDef_80 d (some 0) - lam * ((1 + s) * d - M) * optionDef_31 (some 0) +
            lam * ((1 + s) * d - M) * optionDef_119 (some 0) := by rw [hx0, hw1, hm1, hg1]; linarith
        have aux_sym_8407 : τ (auxDef_14028 R 1) ≤ (1 + s) * lam * optionDef_80 d (some 1) - lam * ((1 + s) * d - M) * optionDef_31 (some 1) +
            lam * ((1 + s) * d - M) * optionDef_119 (some 1) := by rw [hx1, aux_sym_5848, aux_sym_3668, hg2]; linarith
        have aux_sym_6691 : τ (auxDef_14028 R 2) ≤ (1 + s) * lam * optionDef_80 d (some 2) - lam * ((1 + s) * d - M) * optionDef_31 (some 2) +
            lam * ((1 + s) * d - M) * optionDef_119 (some 2) := by rw [hx2, h_step_26305, aux_sym_1236, hg3]; linarith
        fin_cases i <;> first | exact aux_sym_3389 | exact aux_sym_8407 | exact aux_sym_6691
    · obtain ⟨aux_sym_6854, aux_sym_8380, T1, aux_sym_1183, h_step_30236, aux_sym_4786, aux_sym_9572, aux_sym_10464, h_step_12015, ht, h1, hT⟩ := h_step_16576 a ha
      rw [hT]
      simp only [hw0, hw1, aux_sym_5848, h_step_26305, hm0, hm1, aux_sym_3668, aux_sym_1236, hg0, hg1, hg2, hg3]
      have hc : 0 ≤ lam * ((1 + s) * d - M) := mul_nonneg aux_sym_6910 (by linarith)
      have aux_sym_514 : 0 ≤ aux_sym_1183 - ((t : ℝ) - 1) := by linarith
      subst h_step_12015
      nlinarith [mul_nonneg hc aux_sym_514]
  ·
    refine aeval_mem_lem_3 (ω := fun l => optionDef_31 l - optionDef_119 l) ?_ (aux_iff_lem_1923.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine aux_iff_lem_1923.2 fun a _ => ?_
        show (optionDef_31 none - optionDef_119 none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ _
        rw [hm0, hg0, sub_self, zero_mul]
        exact aux_le_lem_931 (fun l => by unfold auxDef_5544; split_ifs <;> norm_num) a
      · refine aux_mem_lem_1762 (mul_le_mul_of_nonneg_right ?_ (aux_lt_lem_377 _).le)
        show optionDef_31 (some i) - optionDef_119 (some i) ≤ auxDef_5544 R (auxDef_14028 R i)
        have c0 : optionDef_31 (some 0) - optionDef_119 (some 0) ≤ auxDef_5544 R (auxDef_14028 R 0) := by rw [hx0, hm1, hg1]; simp [auxDef_5544]
        have c1 : optionDef_31 (some 1) - optionDef_119 (some 1) ≤ auxDef_5544 R (auxDef_14028 R 1) := by rw [hx1, aux_sym_3668, hg2]; simp [auxDef_5544]
        have c2 : optionDef_31 (some 2) - optionDef_119 (some 2) ≤ auxDef_5544 R (auxDef_14028 R 2) := by rw [hx2, aux_sym_1236, hg3]; simp [auxDef_5544]
        fin_cases i <;> first | exact c0 | exact c1 | exact c2
    · obtain ⟨aux_sym_6854, aux_sym_8380, T1, aux_sym_1183, h_step_30236, aux_sym_4786, aux_sym_9572, aux_sym_10464, h_step_12015, ht, h1, hT⟩ := h_step_16576 a ha
      rw [hT]
      simp only [hm0, hm1, aux_sym_3668, aux_sym_1236, hg0, hg1, hg2, hg3]
      linarith

end aux_sym_5167.AuxNs191
