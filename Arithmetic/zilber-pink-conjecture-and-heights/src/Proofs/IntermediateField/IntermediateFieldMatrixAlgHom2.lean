module
public import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix33

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

def auxDef_12882 (j : Fin g) : auxDef_8359 g := ⟨(j, j), le_rfl⟩

def AuxNs2141 (m : auxDef_8359 g → ℤ) : Prop :=
  ∀ p : auxDef_8359 g, 2 * |m p| ≤ m (auxDef_12882 p.1.1) + m (auxDef_12882 p.1.2)

def aux_sym_5547 (m : auxDef_8359 g → ℤ) : ℤ := ∑ j, m (auxDef_12882 j)

def complexDef_264 (M d : ℕ) (m : auxDef_8359 g → ℤ) (x : optionDef_95 g → ℂ) : ℂ :=
  x none ^ d * exp (2 * Real.pi * I * ∑ p, (m p : ℂ) * x (some p) / (M : ℂ) ^ 2)

def aux_sym_6098 (M : ℕ) : Subfield ℂ := (IntermediateField.adjoin ℚ {auxDef_11426 M}).toSubfield

def AuxNs3064 (L : Subfield ℂ) (M : ℕ) (F : aux_sym_765 g) : Prop :=
  ∃ (I : Type) (d : I → ℕ) (m : I → auxDef_8359 g → ℤ) (a : I → ℂ),
    (∀ i, a i ∈ L) ∧ (∀ i, AuxNs2141 (m i)) ∧
    (∀ D B : ℕ, {i | d i ≤ D ∧ aux_sym_5547 (m i) ≤ B}.Finite) ∧
    ∀ x : aux_sym_1936 g, HasSum (fun i => a i * complexDef_264 M (d i) (m i) x.1) (F.1 x) ∧
      Summable fun i => ‖a i * complexDef_264 M (d i) (m i) x.1‖

theorem aux_le_lem_2018 {m : auxDef_8359 g → ℤ} (h : AuxNs2141 m) : 0 ≤ aux_sym_5547 m := by
  refine Finset.sum_nonneg fun j _ => ?_
  have h1 : 2 * |m (auxDef_12882 j)| ≤ m (auxDef_12882 j) + m (auxDef_12882 j) := h (auxDef_12882 j)
  have h2 := abs_nonneg (m (auxDef_12882 j))
  linarith

theorem AuxNs2141.add {m m' : auxDef_8359 g → ℤ} (h : AuxNs2141 m)
    (h' : AuxNs2141 m') : AuxNs2141 (m + m') := by
  intro p
  have h1 := h p
  have h2 := h' p
  have h3 := abs_add_le (m p) (m' p)
  simp only [Pi.add_apply]
  linarith

theorem AuxNs3064.mono {L L' : Subfield ℂ} {M : ℕ} {F : aux_sym_765 g} (h : L ≤ L') (hF : AuxNs3064 L M F) :
    AuxNs3064 L' M F := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  exact ⟨I, d, m, a, fun i => h (ha i), hm, hfin, hs⟩

private theorem aux_lem_18233 : AuxNs2141 (0 : auxDef_8359 g → ℤ) := by
  intro p
  simp

private theorem eq_of_complex_lem_342 (M d : ℕ) (x : optionDef_95 g → ℂ) :
    complexDef_264 M d (0 : auxDef_8359 g → ℤ) x = x none ^ d := by
  simp [complexDef_264]

theorem alg_hom_complex_of_subfield_lem {L : Subfield ℂ} (M : ℕ) {a : ℂ} (ha : a ∈ L) :
    AuxNs3064 L M (algebraMap ℂ (aux_sym_765 g) a) := by
  refine ⟨Unit, fun _ => 0, fun _ => 0, fun _ => a, fun _ => ha, fun _ => aux_lem_18233,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have aux_sym_6589 : (algebraMap ℂ (aux_sym_765 g) a).1 x = a := rfl
  rw [aux_sym_6589]
  convert hasSum_fintype (fun _ : Unit => a * complexDef_264 M 0 (0 : auxDef_8359 g → ℤ) x.1) using 1
  simp [eq_of_complex_lem_342]

theorem of_subfield_complex_lem_12 (L : Subfield ℂ) (M : ℕ) : AuxNs3064 L M (auxDef_13853 g) := by
  refine ⟨Unit, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => L.one_mem, fun _ => aux_lem_18233,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have aux_sym_6589 : (auxDef_13853 g).1 x = x.1 none := rfl
  rw [aux_sym_6589]
  convert hasSum_fintype (fun _ : Unit => 1 * complexDef_264 M 1 (0 : auxDef_8359 g → ℤ) x.1) using 1
  simp [eq_of_complex_lem_342]

theorem AuxNs3064.add {L : Subfield ℂ} {M : ℕ} {F G : aux_sym_765 g} (hF : AuxNs3064 L M F)
    (hG : AuxNs3064 L M G) : AuxNs3064 L M (F + G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  obtain ⟨J, d', m', a', ha', hm', h_step_30417, hs'⟩ := hG
  refine ⟨I ⊕ J, Sum.elim d d', Sum.elim m m', Sum.elim a a', ?_, ?_, ?_, fun x => ?_⟩
  · rintro (i | j)
    exacts [ha i, ha' j]
  · rintro (i | j)
    exacts [hm i, hm' j]
  · intro D B
    refine (((hfin D B).image Sum.inl).union ((h_step_30417 D B).image Sum.inr)).subset ?_
    rintro (i | j) hi
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨j, hi, rfl⟩
  · have aux_sym_6589 : (F + G).1 x = F.1 x + G.1 x := rfl
    rw [aux_sym_6589]
    exact ⟨HasSum.sum (hs x).1 (hs' x).1, Summable.sum _ (hs x).2 (hs' x).2⟩

theorem AuxNs3064.smul {L : Subfield ℂ} {M : ℕ} {F : aux_sym_765 g} (hF : AuxNs3064 L M F) {a : ℂ}
    (ha : a ∈ L) : AuxNs3064 L M (a • F) := by
  obtain ⟨I, d, m, b, hb, hm, hfin, hs⟩ := hF
  refine ⟨I, d, m, fun i => a * b i, fun i => L.mul_mem ha (hb i), hm, hfin, fun x => ?_⟩
  have aux_sym_6589 : (a • F).1 x = a * F.1 x := rfl
  rw [aux_sym_6589]
  refine ⟨?_, ?_⟩
  · simpa only [mul_assoc] using (hs x).1.mul_left a
  · simpa only [mul_assoc, norm_mul] using (hs x).2.mul_left ‖a‖

private theorem complex_eq_lem_359 {M : ℕ} (hM : M ≠ 0) (d : ℕ) (m : auxDef_8359 g → ℤ)
    (x : optionDef_95 g → ℂ) (p : auxDef_8359 g) :
    complexDef_264 M d m (x + ((M : ℂ) ^ 2) • Pi.single (some p) 1) = complexDef_264 M d m x := by
  set y : optionDef_95 g → ℂ := x + ((M : ℂ) ^ 2) • Pi.single (some p) 1 with hy
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hM)
  have h_step_12338 : ∀ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + if p = q then (m p : ℂ) else 0 := by
    intro q
    by_cases hq : p = q
    · subst hq
      simp only [hy, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ite_true]
      field_simp
    · have hq' : (some q : optionDef_95 g) ≠ some p := fun e => hq (Option.some.inj e).symm
      simp [hy, hq, hq']
  have hsum : ∑ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      ∑ q, (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + (m p : ℂ) := by
    rw [Finset.sum_congr rfl fun q _ => h_step_12338 q, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  have hnone : y none = x none := by
    simp [hy]
  have aux_sym_4200 : exp (2 * Real.pi * I * (m p : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * I * (m p : ℂ) = (m p : ℂ) * (2 * Real.pi * I) by ring]
    exact exp_int_mul_two_pi_mul_I (m p)
  unfold complexDef_264
  rw [hnone, hsum, mul_add, exp_add, aux_sym_4200, mul_one]

theorem AuxNs3064.aux_lem_422 {L : Subfield ℂ} {M : ℕ} {F : aux_sym_765 g} (hF : AuxNs3064 L M F)
    (x : aux_sym_1936 g) (p : auxDef_8359 g) (hx : x.1 + ((M : ℂ) ^ 2) • Pi.single (some p) 1 ∈ aux_sym_1936 g) :
    F.1 ⟨_, hx⟩ = F.1 x := by
  rcases eq_or_ne M 0 with rfl | hM
  · have hxx : (⟨_, hx⟩ : aux_sym_1936 g) = x := Subtype.ext (by simp)
    rw [hxx]
  obtain ⟨I, d, m, a, -, -, -, hs⟩ := hF
  have h1 := (hs ⟨_, hx⟩).1
  have h2 := (hs x).1
  simp only [complex_eq_lem_359 hM] at h1
  exact h1.unique h2

end aux_sym_5167.aux_sym_6953
