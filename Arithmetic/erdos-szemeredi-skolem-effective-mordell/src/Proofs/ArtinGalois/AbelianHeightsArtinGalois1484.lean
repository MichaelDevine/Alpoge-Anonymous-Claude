module
public import Proofs.MatrixLinear.AbelianHeightsSubmoduleExistsPred54

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

def artinGaloisDef_1484 (j : Fin g) : matrixDef_580 g := ⟨(j, j), le_rfl⟩

def ArtinGaloisNs900 (m : matrixDef_580 g → ℤ) : Prop :=
  ∀ p : matrixDef_580 g, 2 * |m p| ≤ m (artinGaloisDef_1484 p.1.1) + m (artinGaloisDef_1484 p.1.2)

def sumDef_322 (m : matrixDef_580 g → ℤ) : ℤ := ∑ j, m (artinGaloisDef_1484 j)

def sumDef_284 (M d : ℕ) (m : matrixDef_580 g → ℤ) (x : matrixDef_596 g → ℂ) : ℂ :=
  x none ^ d * exp (2 * Real.pi * I * ∑ p, (m p : ℂ) * x (some p) / (M : ℂ) ^ 2)

def artinGaloisDef_914 (M : ℕ) : Subfield ℂ := (IntermediateField.adjoin ℚ {matrixLinearDef_1310 M}).toSubfield

def ConvexMeasureNs942 (L : Subfield ℂ) (M : ℕ) (F : combinatoricsGraphDef_64 g) : Prop :=
  ∃ (I : Type) (d : I → ℕ) (m : I → matrixDef_580 g → ℤ) (a : I → ℂ),
    (∀ i, a i ∈ L) ∧ (∀ i, ArtinGaloisNs900 (m i)) ∧
    (∀ D B : ℕ, {i | d i ≤ D ∧ sumDef_322 (m i) ≤ B}.Finite) ∧
    ∀ x : absDef_104 g, HasSum (fun i => a i * sumDef_284 M (d i) (m i) x.1) (F.1 x) ∧
      Summable fun i => ‖a i * sumDef_284 M (d i) (m i) x.1‖

theorem abs_le_lem_448 {m : matrixDef_580 g → ℤ} (h : ArtinGaloisNs900 m) : 0 ≤ sumDef_322 m := by
  refine Finset.sum_nonneg fun j _ => ?_
  have h1 : 2 * |m (artinGaloisDef_1484 j)| ≤ m (artinGaloisDef_1484 j) + m (artinGaloisDef_1484 j) := h (artinGaloisDef_1484 j)
  have h2 := abs_nonneg (m (artinGaloisDef_1484 j))
  linarith

theorem ArtinGaloisNs900.add {m m' : matrixDef_580 g → ℤ} (h : ArtinGaloisNs900 m)
    (h' : ArtinGaloisNs900 m') : ArtinGaloisNs900 (m + m') := by
  intro p
  have h1 := h p
  have h2 := h' p
  have h3 := abs_add_le (m p) (m' p)
  simp only [Pi.add_apply]
  linarith

theorem ConvexMeasureNs942.mono {L L' : Subfield ℂ} {M : ℕ} {F : combinatoricsGraphDef_64 g} (h : L ≤ L') (hF : ConvexMeasureNs942 L M F) :
    ConvexMeasureNs942 L' M F := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  exact ⟨I, d, m, a, fun i => h (ha i), hm, hfin, hs⟩

private theorem artin_galois_eq_lem_5704 : ArtinGaloisNs900 (0 : matrixDef_580 g → ℤ) := by
  intro p
  simp

private theorem artin_galois_eq_lem_3234 (M d : ℕ) (x : matrixDef_596 g → ℂ) :
    sumDef_284 M d (0 : matrixDef_580 g → ℤ) x = x none ^ d := by
  simp [sumDef_284]

theorem artin_galois_prop_lem_3114 {L : Subfield ℂ} (M : ℕ) {a : ℂ} (ha : a ∈ L) :
    ConvexMeasureNs942 L M (algebraMap ℂ (combinatoricsGraphDef_64 g) a) := by
  refine ⟨Unit, fun _ => 0, fun _ => 0, fun _ => a, fun _ => ha, fun _ => artin_galois_eq_lem_5704,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have core_arithmetic_eq_lem_15176 : (algebraMap ℂ (combinatoricsGraphDef_64 g) a).1 x = a := rfl
  rw [core_arithmetic_eq_lem_15176]
  convert hasSum_fintype (fun _ : Unit => a * sumDef_284 M 0 (0 : matrixDef_580 g → ℤ) x.1) using 1
  simp [artin_galois_eq_lem_3234]

theorem artin_galois_eq_lem_5444 (L : Subfield ℂ) (M : ℕ) : ConvexMeasureNs942 L M (combinatoricsGraphDef_670 g) := by
  refine ⟨Unit, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => L.one_mem, fun _ => artin_galois_eq_lem_5704,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have core_arithmetic_eq_lem_15176 : (combinatoricsGraphDef_670 g).1 x = x.1 none := rfl
  rw [core_arithmetic_eq_lem_15176]
  convert hasSum_fintype (fun _ : Unit => 1 * sumDef_284 M 1 (0 : matrixDef_580 g → ℤ) x.1) using 1
  simp [artin_galois_eq_lem_3234]

theorem ConvexMeasureNs942.add {L : Subfield ℂ} {M : ℕ} {F G : combinatoricsGraphDef_64 g} (hF : ConvexMeasureNs942 L M F)
    (hG : ConvexMeasureNs942 L M G) : ConvexMeasureNs942 L M (F + G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  obtain ⟨J, d', m', a', ha', hm', h_prod_hyp_16, hs'⟩ := hG
  refine ⟨I ⊕ J, Sum.elim d d', Sum.elim m m', Sum.elim a a', ?_, ?_, ?_, fun x => ?_⟩
  · rintro (i | j)
    exacts [ha i, ha' j]
  · rintro (i | j)
    exacts [hm i, hm' j]
  · intro D B
    refine (((hfin D B).image Sum.inl).union ((h_prod_hyp_16 D B).image Sum.inr)).subset ?_
    rintro (i | j) hi
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨j, hi, rfl⟩
  · have core_arithmetic_eq_lem_15176 : (F + G).1 x = F.1 x + G.1 x := rfl
    rw [core_arithmetic_eq_lem_15176]
    exact ⟨HasSum.sum (hs x).1 (hs' x).1, Summable.sum _ (hs x).2 (hs' x).2⟩

theorem ConvexMeasureNs942.smul {L : Subfield ℂ} {M : ℕ} {F : combinatoricsGraphDef_64 g} (hF : ConvexMeasureNs942 L M F) {a : ℂ}
    (ha : a ∈ L) : ConvexMeasureNs942 L M (a • F) := by
  obtain ⟨I, d, m, b, hb, hm, hfin, hs⟩ := hF
  refine ⟨I, d, m, fun i => a * b i, fun i => L.mul_mem ha (hb i), hm, hfin, fun x => ?_⟩
  have core_arithmetic_eq_lem_15176 : (a • F).1 x = a * F.1 x := rfl
  rw [core_arithmetic_eq_lem_15176]
  refine ⟨?_, ?_⟩
  · simpa only [mul_assoc] using (hs x).1.mul_left a
  · simpa only [mul_assoc, norm_mul] using (hs x).2.mul_left ‖a‖

private theorem artin_galois_eq_lem_4912 {M : ℕ} (hM : M ≠ 0) (d : ℕ) (m : matrixDef_580 g → ℤ)
    (x : matrixDef_596 g → ℂ) (p : matrixDef_580 g) :
    sumDef_284 M d m (x + ((M : ℂ) ^ 2) • Pi.single (some p) 1) = sumDef_284 M d m x := by
  set y : matrixDef_596 g → ℂ := x + ((M : ℂ) ^ 2) • Pi.single (some p) 1 with hy
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hM)
  have h_abs_hyp_36 : ∀ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + if p = q then (m p : ℂ) else 0 := by
    intro q
    by_cases hq : p = q
    · subst hq
      simp only [hy, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ite_true]
      field_simp
    · have hq' : (some q : matrixDef_596 g) ≠ some p := fun e => hq (Option.some.inj e).symm
      simp [hy, hq, hq']
  have hsum : ∑ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      ∑ q, (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + (m p : ℂ) := by
    rw [Finset.sum_congr rfl fun q _ => h_abs_hyp_36 q, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  have hnone : y none = x none := by
    simp [hy]
  have matrix_linear_eq_lem_5150 : exp (2 * Real.pi * I * (m p : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * I * (m p : ℂ) = (m p : ℂ) * (2 * Real.pi * I) by ring]
    exact exp_int_mul_two_pi_mul_I (m p)
  unfold sumDef_284
  rw [hnone, hsum, mul_add, exp_add, matrix_linear_eq_lem_5150, mul_one]

theorem ConvexMeasureNs942.core_arithmetic_eq_lem_206 {L : Subfield ℂ} {M : ℕ} {F : combinatoricsGraphDef_64 g} (hF : ConvexMeasureNs942 L M F)
    (x : absDef_104 g) (p : matrixDef_580 g) (hx : x.1 + ((M : ℂ) ^ 2) • Pi.single (some p) 1 ∈ absDef_104 g) :
    F.1 ⟨_, hx⟩ = F.1 x := by
  rcases eq_or_ne M 0 with rfl | hM
  · have hxx : (⟨_, hx⟩ : absDef_104 g) = x := Subtype.ext (by simp)
    rw [hxx]
  obtain ⟨I, d, m, a, -, -, -, hs⟩ := hF
  have h1 := (hs ⟨_, hx⟩).1
  have h2 := (hs x).1
  simp only [artin_galois_eq_lem_4912 hM] at h1
  exact h1.unique h2

end Arithmetic2.AbelianHeights
