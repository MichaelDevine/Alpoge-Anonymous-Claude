import Proofs.SchemesCurves.MatrixLinearNs1040Log18

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section LocalRing

variable {Y : ArtinGaloisNs80 k K} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)}

private theorem ideal_prop_lem_32 {s t : Y.artin_galois_eq_lem_7100 b} (hs : s ∉ q.asIdeal) (ht : t ∉ q.asIdeal) :
    s * t ∉ q.asIdeal := fun h => (q.isPrime.mem_or_mem h).elim hs ht

private theorem matrix_linear_mem_lem_478 {y w : K} (hy : y ∈ Y.localRing b q) (hw : w ∈ Y.localRing b q) :
    y * w ∈ Y.localRing b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, h_step_hyp_57022⟩ := hw
  refine ⟨s * t, ideal_prop_lem_32 hs ht, ?_⟩
  have e : ((s * t : Y.artin_galois_eq_lem_7100 b) : K) * (y * w) = ((s : K) * y) * ((t : K) * w) := by
    rw [MulMemClass.coe_mul]; ring
  rw [e]
  exact mul_mem hsy h_step_hyp_57022

private theorem matrix_linear_mem_lem_236 {y w : K} (hy : y ∈ Y.localRing b q) (hw : w ∈ Y.localRing b q) :
    y + w ∈ Y.localRing b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, h_step_hyp_57022⟩ := hw
  refine ⟨s * t, ideal_prop_lem_32 hs ht, ?_⟩
  have e : ((s * t : Y.artin_galois_eq_lem_7100 b) : K) * (y + w) =
      (t : K) * ((s : K) * y) + (s : K) * ((t : K) * w) := by
    rw [MulMemClass.coe_mul]; ring
  rw [e]
  exact add_mem (mul_mem t.2 hsy) (mul_mem s.2 h_step_hyp_57022)

private theorem matrix_linear_mem_lem_1714 {y : K} (hy : y ∈ Y.localRing b q) : -y ∈ Y.localRing b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  exact ⟨s, hs, by rw [mul_neg]; exact neg_mem hsy⟩

variable (Y b q) in
private def artinGaloisDef_430 : Subring K where
  carrier := Y.localRing b q
  mul_mem' := matrix_linear_mem_lem_478
  one_mem' := schemes_curves_mem_of_prime_lem_6 Y b q (one_mem _)
  add_mem' := matrix_linear_mem_lem_236
  zero_mem' := schemes_curves_mem_of_prime_lem_6 Y b q (zero_mem _)
  neg_mem' := matrix_linear_mem_lem_1714

private theorem matrix_linear_iff_lem_320 {y : K} : y ∈ artinGaloisDef_430 Y b q ↔ y ∈ Y.localRing b q := Iff.rfl

private theorem matrix_linear_mem_lem_132 {y w : K} (hy : y ∈ Y.localRing b q) (hw : w ∈ Y.localRing b q) :
    y - w ∈ Y.localRing b q := by
  rw [sub_eq_add_neg]; exact matrix_linear_mem_lem_236 hy (matrix_linear_mem_lem_1714 hw)

private theorem ideal_mem_lem_254 {ι : Type} [Finite ι] (y : ι → K)
    (hy : ∀ i, y i ∈ Y.localRing b q) :
    ∃ t : Y.artin_galois_eq_lem_7100 b, t ∉ q.asIdeal ∧ ∀ i, (t : K) * y i ∈ Y.artin_galois_eq_lem_7100 b := by
  classical
  have := Fintype.ofFinite ι
  choose s hs hsy using hy
  refine ⟨∏ i, s i, fun h => ?_, fun i => ?_⟩
  · exact (q.asIdeal.primeCompl.prod_mem fun i _ => hs i) h
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have e : (((∏ j ∈ Finset.univ.erase i, s j) * s i : Y.artin_galois_eq_lem_7100 b) : K) * y i =
        ((∏ j ∈ Finset.univ.erase i, s j : Y.artin_galois_eq_lem_7100 b) : K) * ((s i : K) * y i) := by
      rw [MulMemClass.coe_mul]; ring
    rw [e]
    exact mul_mem (Subtype.prop _) (hsy i)

private theorem matrix_linear_mem_lem_2488 (E : Derivation k K K) (hE : ∀ y ∈ Y.artin_galois_eq_lem_7100 b, E y ∈ Y.artin_galois_eq_lem_7100 b)
    {y : K} (hy : y ∈ Y.localRing b q) : E y ∈ Y.localRing b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  refine ⟨s * s, ideal_prop_lem_32 hs hs, ?_⟩
  have e : ((s * s : Y.artin_galois_eq_lem_7100 b) : K) * E y =
      (s : K) * E ((s : K) * y) - E (s : K) * ((s : K) * y) := by
    rw [E.leibniz, smul_eq_mul, smul_eq_mul, MulMemClass.coe_mul]; ring
  rw [e]
  exact sub_mem (mul_mem s.2 (hE _ hsy)) (mul_mem (hE _ s.2) hsy)

private theorem matrix_linear_mem_lem_2546 (E : Derivation k K K)
    (hE : ∀ i, E (Y.x i / Y.x b) ∈ Y.artin_galois_eq_lem_7100 b) : ∀ y ∈ Y.artin_galois_eq_lem_7100 b, E y ∈ Y.artin_galois_eq_lem_7100 b := by
  intro y hy
  have hy' : y ∈ Algebra.adjoin k (Set.range fun i => Y.x i / Y.x b) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hE i
  | algebraMap r => rw [E.map_algebraMap]; exact zero_mem _
  | add x w _ _ hx hw => rw [map_add]; exact add_mem hx hw
  | mul x w hx' hw' hx hw =>
    have hx'' : x ∈ Y.artin_galois_eq_lem_7100 b := hx'
    have hw'' : w ∈ Y.artin_galois_eq_lem_7100 b := hw'
    rw [E.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx'' hw) (mul_mem hw'' hx)

private theorem matrix_linear_iff_of_submodule_lem_58 {J : Submodule (Y.artin_galois_eq_lem_7100 b) K} {w : SchemesCurvesStruct252 k K} :
    w ∈ submoduleSubmoduleDef_18 Y b J ↔ (∀ y ∈ Y.artin_galois_eq_lem_7100 b, w.1 y ∈ Y.artin_galois_eq_lem_7100 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.artin_galois_eq_lem_7100 b := Iff.rfl

end LocalRing

private theorem sum_prod_mem_lem_100 {ι : Type} (E : Derivation k K K) {z : ι → K} (hz : ∀ i, z i ≠ 0)
    (a : ι → ℕ) (S : Finset ι) :
    E (∏ i ∈ S, z i ^ a i) = (∑ i ∈ S, (a i : K) * (E (z i) / z i)) * ∏ i ∈ S, z i ^ a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, E.leibniz, ih, E.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    have h_step_hyp_364 := hz j
    rcases Nat.eq_zero_or_pos (a j) with h | h
    · simp only [h, Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, mul_zero, add_zero]
    · obtain ⟨r, hr⟩ : ∃ r, a j = r + 1 := ⟨a j - 1, by omega⟩
      simp only [hr, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

variable [CharZero k] {n s d : ℕ} {Y₀ Y : ArtinGaloisNs80 k K} {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
  {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)} {z : Fin n → K}
  {a : Fin n → ℕ} {l : Fin s}

omit [CharZero k] in
private theorem prod_eq_lem_92 (hz : ∀ i, z i ≠ 0) (D : Derivation k K K) (m : Fin n)
    (hD : ∀ i, D (z i) = if i = m then 1 else 0) :
    logDef_18 z a m * D (∏ i, z i ^ a i) = (a m : K) * ∏ i, z i ^ a i := by
  rw [sum_prod_mem_lem_100 D hz a, ← mul_assoc]
  congr 1
  simp only [hD, ite_div, one_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  unfold logDef_18
  split_ifs with h
  · field_simp [hz m]
  · have h0 : a m = 0 := by omega
    simp [h0]

omit [CharZero k] in
private theorem matrix_linear_mem_lem_2446 (hloc : IsMvpolyPolyPropPred60 Y₀ Y g d b₀ b q z a l) (m : Fin n) :
    logDef_18 z a m ∈ Y.localRing b q := by
  unfold logDef_18
  split_ifs
  · exact (hloc.1 m).1
  · exact schemes_curves_mem_of_prime_lem_6 Y b q (one_mem _)

omit [CharZero k] in
private theorem matrix_linear_ne_zero_lem_276 (hloc : IsMvpolyPolyPropPred60 Y₀ Y g d b₀ b q z a l) :
    mvpolyPolyDef_1342 Y₀ g d b₀ l ≠ 0 :=
  div_ne_zero hloc.2.2.1 (pow_ne_zero _ (Y₀.x_ne b₀))

omit [CharZero k] in
private theorem prod_ne_zero_lem_18 (hloc : IsMvpolyPolyPropPred60 Y₀ Y g d b₀ b q z a l) :
    ∏ i, z i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hloc.1 i).2.1

omit [CharZero k] in
private theorem matrix_linear_mem_lem_2066 (hloc : IsMvpolyPolyPropPred60 Y₀ Y g d b₀ b q z a l)
    (D : Derivation k K K) (m : Fin n) (hD : ∀ i, D (z i) = if i = m then 1 else 0)
    (prop_fld_2140 : ∀ w ∈ Y.localRing b q, D w ∈ Y.localRing b q) (l' : Fin s) :
    logDef_18 z a m * D (mvpolyPolyDef_1342 Y₀ g d b₀ l') / mvpolyPolyDef_1342 Y₀ g d b₀ l ∈ Y.localRing b q := by
  have core_arithmetic_eq_zero_lem_46 := matrix_linear_ne_zero_lem_276 hloc
  have hπ := prod_ne_zero_lem_18 hloc
  have h_eq_hyp_3704 := prod_eq_lem_92 (a := a) (fun i => (hloc.1 i).2.1) D m hD
  obtain ⟨u, hu, hfu⟩ : ∃ u ∈ Y.localRing b q, mvpolyPolyDef_1342 Y₀ g d b₀ l' = u * ∏ i, z i ^ a i :=
    ⟨_, hloc.2.2.2.2 l', (div_mul_cancel₀ _ hπ).symm⟩
  obtain ⟨w, hw, h_dvd_hyp_206⟩ : ∃ w ∈ Y.localRing b q, ∏ i, z i ^ a i = w * mvpolyPolyDef_1342 Y₀ g d b₀ l :=
    ⟨_, hloc.2.2.2.1, (div_mul_cancel₀ _ core_arithmetic_eq_zero_lem_46).symm⟩
  have e : logDef_18 z a m * D (mvpolyPolyDef_1342 Y₀ g d b₀ l') / mvpolyPolyDef_1342 Y₀ g d b₀ l =
      ((a m : K) * u + logDef_18 z a m * D u) * w := by
    rw [hfu, D.leibniz, smul_eq_mul, smul_eq_mul]
    have e2 : logDef_18 z a m * (u * D (∏ i, z i ^ a i) + (∏ i, z i ^ a i) * D u) =
        u * (logDef_18 z a m * D (∏ i, z i ^ a i)) +
          (∏ i, z i ^ a i) * (logDef_18 z a m * D u) := by
      ring
    rw [e2, h_eq_hyp_3704, h_dvd_hyp_206]
    field_simp
  rw [e]
  refine matrix_linear_mem_lem_478 (matrix_linear_mem_lem_236 (matrix_linear_mem_lem_478 ?_ hu) (matrix_linear_mem_lem_478 (matrix_linear_mem_lem_2446 hloc m)
    (prop_fld_2140 u hu))) hw
  exact schemes_curves_mem_of_prime_lem_6 Y b q (natCast_mem _ _)

omit [CharZero k] in
private theorem prod_mem_lem_48 (hloc : IsMvpolyPolyPropPred60 Y₀ Y g d b₀ b q z a l) {h : K}
    (hh : h ∈ submoduleMvpolyPolyDef_6 Y₀ Y g d b₀ b) : h / ∏ i, z i ^ a i ∈ Y.localRing b q := by
  have hh' : h ∈ Submodule.span (Y.artin_galois_eq_lem_7100 b) (Set.range (mvpolyPolyDef_1342 Y₀ g d b₀)) := hh
  clear hh
  induction hh' using Submodule.span_induction with
  | mem x hx => obtain ⟨l', rfl⟩ := hx; exact hloc.2.2.2.2 l'
  | zero => rw [zero_div]; exact schemes_curves_mem_of_prime_lem_6 Y b q (zero_mem _)
  | add x w _ _ hx hw => rw [add_div]; exact matrix_linear_mem_lem_236 hx hw
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact matrix_linear_mem_lem_478 (schemes_curves_mem_of_prime_lem_6 Y b q r.2) hx

omit [CharZero k] in
private theorem matrix_linear_mem_lem_872 (E : Derivation k K K) (hE : ∀ y ∈ Y.artin_galois_eq_lem_7100 b, E y ∈ Y.artin_galois_eq_lem_7100 b)
    (hgen : ∀ l', E (mvpolyPolyDef_1342 Y₀ g d b₀ l') ∈ submoduleMvpolyPolyDef_6 Y₀ Y g d b₀ b) :
    ∀ h ∈ submoduleMvpolyPolyDef_6 Y₀ Y g d b₀ b, E h ∈ submoduleMvpolyPolyDef_6 Y₀ Y g d b₀ b := by
  intro h hh
  have hh' : h ∈ Submodule.span (Y.artin_galois_eq_lem_7100 b) (Set.range (mvpolyPolyDef_1342 Y₀ g d b₀)) := hh
  clear hh
  induction hh' using Submodule.span_induction with
  | mem x hx => obtain ⟨l', rfl⟩ := hx; exact hgen l'
  | zero => rw [map_zero]; exact zero_mem _
  | add x w _ _ hx hw => rw [map_add]; exact add_mem hx hw
  | smul r x hx' hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, E.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x]
    have hx'' : x ∈ submoduleMvpolyPolyDef_6 Y₀ Y g d b₀ b := hx'
    exact add_mem ((submoduleMvpolyPolyDef_6 Y₀ Y g d b₀ b).smul_mem r hx)
      ((submoduleMvpolyPolyDef_6 Y₀ Y g d b₀ b).smul_mem ⟨E r, hE r r.2⟩ hx'')

private theorem matrix_linear_mem_lem_600 (hloc : IsMvpolyPolyPropPred60 Y₀ Y g d b₀ b q z a l) (E : Derivation k K K)
    (h_closed_hyp_24 : ∀ y ∈ Y.artin_galois_eq_lem_7100 b, E y ∈ Y.artin_galois_eq_lem_7100 b)
    (h_le_hyp_12090 : ∀ h ∈ submoduleMvpolyPolyDef_6 Y₀ Y g d b₀ b, E h ∈ submoduleMvpolyPolyDef_6 Y₀ Y g d b₀ b) (m : Fin n)
    (ham : 0 < a m) : E (z m) / z m ∈ Y.localRing b q := by
  classical
  have hz : ∀ i, z i ≠ 0 := fun i => (hloc.1 i).2.1
  have h_mem_hyp_2126 : ∀ i, z i ∈ Y.localRing b q := fun i => (hloc.1 i).1
  have h_step_hyp_38904 : ∀ y ∈ Y.localRing b q, E y ∈ Y.localRing b q := fun y hy => matrix_linear_mem_lem_2488 E h_closed_hyp_24 hy
  have core_arithmetic_eq_zero_lem_46 := matrix_linear_ne_zero_lem_276 hloc
  have hπ := prod_ne_zero_lem_18 hloc
  obtain ⟨w, hw, h_dvd_hyp_206⟩ : ∃ w ∈ Y.localRing b q, ∏ i, z i ^ a i = w * mvpolyPolyDef_1342 Y₀ g d b₀ l :=
    ⟨_, hloc.2.2.2.1, (div_mul_cancel₀ _ core_arithmetic_eq_zero_lem_46).symm⟩
  have hfl : mvpolyPolyDef_1342 Y₀ g d b₀ l ∈ submoduleMvpolyPolyDef_6 Y₀ Y g d b₀ b := Submodule.subset_span ⟨l, rfl⟩
  have h1 : E (∏ i, z i ^ a i) / ∏ i, z i ^ a i ∈ Y.localRing b q := by
    have e : E (∏ i, z i ^ a i) = E w * mvpolyPolyDef_1342 Y₀ g d b₀ l + w * E (mvpolyPolyDef_1342 Y₀ g d b₀ l) := by
      rw [h_dvd_hyp_206, E.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have e2 : E (∏ i, z i ^ a i) / ∏ i, z i ^ a i = E w * (mvpolyPolyDef_1342 Y₀ g d b₀ l / ∏ i, z i ^ a i) +
        w * (E (mvpolyPolyDef_1342 Y₀ g d b₀ l) / ∏ i, z i ^ a i) := by
      rw [e]; ring
    rw [e2]
    exact matrix_linear_mem_lem_236 (matrix_linear_mem_lem_478 (h_step_hyp_38904 w hw) (hloc.2.2.2.2 l))
      (matrix_linear_mem_lem_478 hw (prod_mem_lem_48 hloc (h_le_hyp_12090 _ hfl)))
  rw [sum_prod_mem_lem_100 E hz a Finset.univ, mul_div_assoc, div_self hπ, mul_one] at h1
  have h_eq_hyp_4406 : ∏ j ∈ Finset.univ.erase m, z j ∈ Y.localRing b q :=
    matrix_linear_iff_lem_320.mp (prod_mem fun j _ => matrix_linear_iff_lem_320.mpr (h_mem_hyp_2126 j))
  have h2 := matrix_linear_mem_lem_478 h1 h_eq_hyp_4406
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), add_mul, Finset.sum_mul] at h2
  have h3 : ∑ i ∈ Finset.univ.erase m, (a i : K) * (E (z i) / z i) *
      ∏ j ∈ Finset.univ.erase m, z j ∈ Y.localRing b q := by
    refine matrix_linear_iff_lem_320.mp (sum_mem fun i hi => matrix_linear_iff_lem_320.mpr ?_)
    have e : (a i : K) * (E (z i) / z i) * ∏ j ∈ Finset.univ.erase m, z j =
        (a i : K) * E (z i) * ∏ j ∈ (Finset.univ.erase m).erase i, z j := by
      rw [← Finset.mul_prod_erase _ _ hi]
      field_simp [hz i]
    rw [e]
    refine matrix_linear_mem_lem_478 (matrix_linear_mem_lem_478 (schemes_curves_mem_of_prime_lem_6 Y b q (natCast_mem _ _))
      (h_step_hyp_38904 _ (h_mem_hyp_2126 i))) ?_
    exact matrix_linear_iff_lem_320.mp (prod_mem fun j _ => matrix_linear_iff_lem_320.mpr (h_mem_hyp_2126 j))
  have h4 : (a m : K) * E (z m) * (∏ j ∈ Finset.univ.erase m, z j) / z m ∈ Y.localRing b q := by
    have := matrix_linear_mem_lem_132 h2 h3
    convert this using 1
    field_simp [hz m]
    ring
  have h5 := (hloc.1 m).2.2 _ (matrix_linear_mem_lem_478 (schemes_curves_mem_of_prime_lem_6 Y b q (natCast_mem _ _))
    (h_step_hyp_38904 _ (h_mem_hyp_2126 m))) h4
  have ha0 : (a m : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ham.ne')
  have hinv : ((a m : K))⁻¹ ∈ Y.localRing b q := by
    refine schemes_curves_mem_of_prime_lem_6 Y b q ?_
    rw [← map_natCast (algebraMap k K), ← map_inv₀]
    exact Subalgebra.algebraMap_mem _ _
  have := matrix_linear_mem_lem_478 hinv h5
  convert this using 1
  field_simp

theorem matrix_linear_exists_lem_1378 (hK : HasTrdeg k K n) (hloc : IsMvpolyPolyPropPred60 Y₀ Y g d b₀ b q z a l) :
    ∃ (D : Fin n → Derivation k K K) (v : Module.Basis (Fin (n + 1)) K (SchemesCurvesStruct252 k K)),
      (∀ m i, D m (z i) = if i = m then 1 else 0) ∧
      (∀ m, ∀ w ∈ Y.localRing b q, D m w ∈ Y.localRing b q) ∧
      ⇑v = schemesCurvesDef_386 (logDef_18 z a) D (Y.x b) ∧
      (∀ (E : Derivation k K K) (c : K), v.repr (E, c) 0 = c + E (Y.x b) / Y.x b ∧
        ∀ m : Fin n, v.repr (E, c) m.succ = E (z m) / logDef_18 z a m) ∧
      (∀ m, ∃ t : Y.artin_galois_eq_lem_7100 b, t ∉ q.asIdeal ∧
        (t : K) • v m ∈ submoduleSubmoduleDef_18 Y b (submoduleMvpolyPolyDef_6 Y₀ Y g d b₀ b)) ∧
      ∀ w ∈ submoduleSubmoduleDef_18 Y b (submoduleMvpolyPolyDef_6 Y₀ Y g d b₀ b), ∀ m, v.repr w m ∈ Y.localRing b q := by
  classical
  obtain ⟨D, hD, prop_fld_2140, hsum⟩ := sum_mem_lem_784 hK hloc
  have hζ : ∀ m, logDef_18 z a m ≠ 0 := fun m => by
    unfold logDef_18
    split_ifs
    exacts [(hloc.1 m).2.1, one_ne_zero]
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_27416⟩ := schemes_curves_eq_of_sum_lem_4 hζ hD hsum
  refine ⟨D, v, hD, prop_fld_2140, core_arithmetic_eq_lem_15176, h_step_hyp_27416, fun m => ?_, fun w hw m => ?_⟩
  · refine Fin.cases ?_ (fun m => ?_) m
    · refine ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
      rw [core_arithmetic_eq_lem_15176, schemesCurvesDef_386, Fin.cons_zero, OneMemClass.coe_one, one_smul]
      refine matrix_linear_iff_of_submodule_lem_58.mpr ⟨fun _ _ => zero_mem _, fun _ _ => zero_mem _, ?_⟩
      simp only [Derivation.zero_apply, zero_div, add_zero]
      exact one_mem _
    · obtain ⟨t₁, ht₁, h₁⟩ := ideal_mem_lem_254 (q := q)
        (fun i : Fin (Y.M + 1) => logDef_18 z a m * D m (Y.x i / Y.x b))
        (fun i => matrix_linear_mem_lem_478 (matrix_linear_mem_lem_2446 hloc m)
          (prop_fld_2140 m _ (schemes_curves_mem_of_prime_lem_6 Y b q (submodule_abs_mem_lem_46 Y b i))))
      obtain ⟨t₂, ht₂, h₂⟩ := ideal_mem_lem_254 (q := q)
        (fun l' : Fin s => logDef_18 z a m * D m (mvpolyPolyDef_1342 Y₀ g d b₀ l') / mvpolyPolyDef_1342 Y₀ g d b₀ l)
        (matrix_linear_mem_lem_2066 hloc (D m) m (hD m) (prop_fld_2140 m))
      refine ⟨t₁ * t₂, ideal_prop_lem_32 ht₁ ht₂, ?_⟩
      have hE : ∀ y ∈ Y.artin_galois_eq_lem_7100 b,
          (((t₁ * t₂ : Y.artin_galois_eq_lem_7100 b) : K) • logDef_18 z a m • D m) y ∈ Y.artin_galois_eq_lem_7100 b := by
        refine matrix_linear_mem_lem_2546 _ fun i => ?_
        have e : (((t₁ * t₂ : Y.artin_galois_eq_lem_7100 b) : K) • logDef_18 z a m • D m) (Y.x i / Y.x b) =
            (t₂ : K) * ((t₁ : K) * (logDef_18 z a m * D m (Y.x i / Y.x b))) := by
          simp only [Derivation.smul_apply, smul_eq_mul, MulMemClass.coe_mul]; ring
        rw [e]
        exact mul_mem t₂.2 (h₁ i)
      have core_arithmetic_eq_zero_lem_46 := matrix_linear_ne_zero_lem_276 hloc
      rw [core_arithmetic_eq_lem_15176, schemesCurvesDef_386, Fin.cons_succ, Prod.smul_mk]
      refine matrix_linear_iff_of_submodule_lem_58.mpr ⟨hE, matrix_linear_mem_lem_872 _ hE fun l' => ?_, ?_⟩
      · have e : (((t₁ * t₂ : Y.artin_galois_eq_lem_7100 b) : K) • logDef_18 z a m • D m) (mvpolyPolyDef_1342 Y₀ g d b₀ l') =
            ((t₁ : K) * ((t₂ : K) * (logDef_18 z a m * D m (mvpolyPolyDef_1342 Y₀ g d b₀ l') /
              mvpolyPolyDef_1342 Y₀ g d b₀ l))) * mvpolyPolyDef_1342 Y₀ g d b₀ l := by
          simp only [Derivation.smul_apply, smul_eq_mul, MulMemClass.coe_mul]
          field_simp
        rw [e]
        exact (submoduleMvpolyPolyDef_6 Y₀ Y g d b₀ b).smul_mem ⟨_, mul_mem t₁.2 (h₂ l')⟩
          (Submodule.subset_span ⟨l, rfl⟩)
      · have e : ((t₁ * t₂ : Y.artin_galois_eq_lem_7100 b) : K) • -(logDef_18 z a m * D m (Y.x b) / Y.x b) +
            (((t₁ * t₂ : Y.artin_galois_eq_lem_7100 b) : K) • logDef_18 z a m • D m) (Y.x b) / Y.x b = 0 := by
          simp only [Derivation.smul_apply, smul_eq_mul]; ring
        rw [e]
        exact zero_mem _
  · obtain ⟨E, c⟩ := w
    obtain ⟨h_closed_hyp_24, h_le_hyp_12090, h_step_hyp_57612⟩ := matrix_linear_iff_of_submodule_lem_58.mp hw
    refine Fin.cases ?_ (fun m => ?_) m
    · rw [(h_step_hyp_27416 E c).1]
      exact schemes_curves_mem_of_prime_lem_6 Y b q h_step_hyp_57612
    · rw [(h_step_hyp_27416 E c).2 m]
      unfold logDef_18
      split_ifs with ham
      · exact matrix_linear_mem_lem_600 hloc E h_closed_hyp_24 h_le_hyp_12090 m ham
      · rw [div_one]
        exact matrix_linear_mem_lem_2488 E h_closed_hyp_24 (hloc.1 m).1

end Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040
