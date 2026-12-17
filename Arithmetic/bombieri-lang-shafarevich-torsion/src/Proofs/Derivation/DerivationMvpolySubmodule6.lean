import Proofs.Derivation.DerivationKaehlerMvpoly10

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section LocalRing

variable {Y : AuxNs400 k K} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.aux_sym_7565 b)}

private theorem aux_lem_10593 {s t : Y.aux_sym_7565 b} (hs : s ∉ q.asIdeal) (ht : t ∉ q.asIdeal) :
    s * t ∉ q.asIdeal := fun h => (q.isPrime.mem_or_mem h).elim hs ht

private theorem aux_mem_lem_508 {y w : K} (hy : y ∈ Y.aux_sym_5398 b q) (hw : w ∈ Y.aux_sym_5398 b q) :
    y * w ∈ Y.aux_sym_5398 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, h_step_50472⟩ := hw
  refine ⟨s * t, aux_lem_10593 hs ht, ?_⟩
  have e : ((s * t : Y.aux_sym_7565 b) : K) * (y * w) = ((s : K) * y) * ((t : K) * w) := by
    rw [MulMemClass.coe_mul]; ring
  rw [e]
  exact mul_mem hsy h_step_50472

private theorem aux_mem_lem_245 {y w : K} (hy : y ∈ Y.aux_sym_5398 b q) (hw : w ∈ Y.aux_sym_5398 b q) :
    y + w ∈ Y.aux_sym_5398 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, h_step_50472⟩ := hw
  refine ⟨s * t, aux_lem_10593 hs ht, ?_⟩
  have e : ((s * t : Y.aux_sym_7565 b) : K) * (y + w) =
      (t : K) * ((s : K) * y) + (s : K) * ((t : K) * w) := by
    rw [MulMemClass.coe_mul]; ring
  rw [e]
  exact add_mem (mul_mem t.2 hsy) (mul_mem s.2 h_step_50472)

private theorem aux_mem_lem_1685 {y : K} (hy : y ∈ Y.aux_sym_5398 b q) : -y ∈ Y.aux_sym_5398 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  exact ⟨s, hs, by rw [mul_neg]; exact neg_mem hsy⟩

variable (Y b q) in
private def subringDef_11 : Subring K where
  carrier := Y.aux_sym_5398 b q
  mul_mem' := aux_mem_lem_508
  one_mem' := aux_mem_lem_524 Y b q (one_mem _)
  add_mem' := aux_mem_lem_245
  zero_mem' := aux_mem_lem_524 Y b q (zero_mem _)
  neg_mem' := aux_mem_lem_1685

private theorem aux_iff_lem_529 {y : K} : y ∈ subringDef_11 Y b q ↔ y ∈ Y.aux_sym_5398 b q := Iff.rfl

private theorem aux_mem_lem_131 {y w : K} (hy : y ∈ Y.aux_sym_5398 b q) (hw : w ∈ Y.aux_sym_5398 b q) :
    y - w ∈ Y.aux_sym_5398 b q := by
  rw [sub_eq_add_neg]; exact aux_mem_lem_245 hy (aux_mem_lem_1685 hw)

private theorem aux_mem_lem_2699 {ι : Type} [Finite ι] (y : ι → K)
    (hy : ∀ i, y i ∈ Y.aux_sym_5398 b q) :
    ∃ t : Y.aux_sym_7565 b, t ∉ q.asIdeal ∧ ∀ i, (t : K) * y i ∈ Y.aux_sym_7565 b := by
  classical
  have := Fintype.ofFinite ι
  choose s hs hsy using hy
  refine ⟨∏ i, s i, fun h => ?_, fun i => ?_⟩
  · exact (q.asIdeal.primeCompl.prod_mem fun i _ => hs i) h
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have e : (((∏ j ∈ Finset.univ.erase i, s j) * s i : Y.aux_sym_7565 b) : K) * y i =
        ((∏ j ∈ Finset.univ.erase i, s j : Y.aux_sym_7565 b) : K) * ((s i : K) * y i) := by
      rw [MulMemClass.coe_mul]; ring
    rw [e]
    exact mul_mem (Subtype.prop _) (hsy i)

private theorem mem_of_derivation_lem_51 (E : Derivation k K K) (hE : ∀ y ∈ Y.aux_sym_7565 b, E y ∈ Y.aux_sym_7565 b)
    {y : K} (hy : y ∈ Y.aux_sym_5398 b q) : E y ∈ Y.aux_sym_5398 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  refine ⟨s * s, aux_lem_10593 hs hs, ?_⟩
  have e : ((s * s : Y.aux_sym_7565 b) : K) * E y =
      (s : K) * E ((s : K) * y) - E (s : K) * ((s : K) * y) := by
    rw [E.leibniz, smul_eq_mul, smul_eq_mul, MulMemClass.coe_mul]; ring
  rw [e]
  exact sub_mem (mul_mem s.2 (hE _ hsy)) (mul_mem (hE _ s.2) hsy)

private theorem mem_of_derivation_lem_53 (E : Derivation k K K)
    (hE : ∀ i, E (Y.x i / Y.x b) ∈ Y.aux_sym_7565 b) : ∀ y ∈ Y.aux_sym_7565 b, E y ∈ Y.aux_sym_7565 b := by
  intro y hy
  have hy' : y ∈ Algebra.adjoin k (Set.range fun i => Y.x i / Y.x b) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hE i
  | algebraMap r => rw [E.map_algebraMap]; exact zero_mem _
  | add x w _ _ hx hw => rw [map_add]; exact add_mem hx hw
  | mul x w hx' hw' hx hw =>
    have hx'' : x ∈ Y.aux_sym_7565 b := hx'
    have hw'' : w ∈ Y.aux_sym_7565 b := hw'
    rw [E.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx'' hw) (mul_mem hw'' hx)

private theorem iff_of_submodule_lem_24 {J : Submodule (Y.aux_sym_7565 b) K} {w : derivationDef_118 k K} :
    w ∈ aux_sym_8051 Y b J ↔ (∀ y ∈ Y.aux_sym_7565 b, w.1 y ∈ Y.aux_sym_7565 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.aux_sym_7565 b := Iff.rfl

end LocalRing

private theorem sum_prod_eq_of_derivation_lem_6 {ι : Type} (E : Derivation k K K) {z : ι → K} (hz : ∀ i, z i ≠ 0)
    (a : ι → ℕ) (S : Finset ι) :
    E (∏ i ∈ S, z i ^ a i) = (∑ i ∈ S, (a i : K) * (E (z i) / z i)) * ∏ i ∈ S, z i ^ a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, E.leibniz, ih, E.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    have h_step_281 := hz j
    rcases Nat.eq_zero_or_pos (a j) with h | h
    · simp only [h, Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, mul_zero, add_zero]
    · obtain ⟨r, hr⟩ : ∃ r, a j = r + 1 := ⟨a j - 1, by omega⟩
      simp only [hr, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

variable [CharZero k] {n s d : ℕ} {Y₀ Y : AuxNs400 k K} {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
  {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.aux_sym_7565 b)} {z : Fin n → K}
  {a : Fin n → ℕ} {l : Fin s}

omit [CharZero k] in
private theorem prod_eq_of_derivation_lem (hz : ∀ i, z i ≠ 0) (D : Derivation k K K) (m : Fin n)
    (hD : ∀ i, D (z i) = if i = m then 1 else 0) :
    aux_sym_1565 z a m * D (∏ i, z i ^ a i) = (a m : K) * ∏ i, z i ^ a i := by
  rw [sum_prod_eq_of_derivation_lem_6 D hz a, ← mul_assoc]
  congr 1
  simp only [hD, ite_div, one_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  unfold aux_sym_1565
  split_ifs with h
  · field_simp [hz m]
  · have h0 : a m = 0 := by omega
    simp [h0]

omit [CharZero k] in
private theorem aux_mem_lem_2411 (hloc : kaehlerMvpolyFinsetDef Y₀ Y g d b₀ b q z a l) (m : Fin n) :
    aux_sym_1565 z a m ∈ Y.aux_sym_5398 b q := by
  unfold aux_sym_1565
  split_ifs
  · exact (hloc.1 m).1
  · exact aux_mem_lem_524 Y b q (one_mem _)

omit [CharZero k] in
private theorem aux_ne_zero_lem_313 (hloc : kaehlerMvpolyFinsetDef Y₀ Y g d b₀ b q z a l) :
    mvpolyAevalDef_106 Y₀ g d b₀ l ≠ 0 :=
  div_ne_zero hloc.2.2.1 (pow_ne_zero _ (Y₀.x_ne b₀))

omit [CharZero k] in
private theorem prod_ne_zero_lem_7 (hloc : kaehlerMvpolyFinsetDef Y₀ Y g d b₀ b q z a l) :
    ∏ i, z i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hloc.1 i).2.1

omit [CharZero k] in
private theorem mem_of_derivation_lem_40 (hloc : kaehlerMvpolyFinsetDef Y₀ Y g d b₀ b q z a l)
    (D : Derivation k K K) (m : Fin n) (hD : ∀ i, D (z i) = if i = m then 1 else 0)
    (aux_sym_9857 : ∀ w ∈ Y.aux_sym_5398 b q, D w ∈ Y.aux_sym_5398 b q) (l' : Fin s) :
    aux_sym_1565 z a m * D (mvpolyAevalDef_106 Y₀ g d b₀ l') / mvpolyAevalDef_106 Y₀ g d b₀ l ∈ Y.aux_sym_5398 b q := by
  have aux_sym_706 := aux_ne_zero_lem_313 hloc
  have hπ := prod_ne_zero_lem_7 hloc
  have h_step_21017 := prod_eq_of_derivation_lem (a := a) (fun i => (hloc.1 i).2.1) D m hD
  obtain ⟨u, hu, hfu⟩ : ∃ u ∈ Y.aux_sym_5398 b q, mvpolyAevalDef_106 Y₀ g d b₀ l' = u * ∏ i, z i ^ a i :=
    ⟨_, hloc.2.2.2.2 l', (div_mul_cancel₀ _ hπ).symm⟩
  obtain ⟨w, hw, h_step_42874⟩ : ∃ w ∈ Y.aux_sym_5398 b q, ∏ i, z i ^ a i = w * mvpolyAevalDef_106 Y₀ g d b₀ l :=
    ⟨_, hloc.2.2.2.1, (div_mul_cancel₀ _ aux_sym_706).symm⟩
  have e : aux_sym_1565 z a m * D (mvpolyAevalDef_106 Y₀ g d b₀ l') / mvpolyAevalDef_106 Y₀ g d b₀ l =
      ((a m : K) * u + aux_sym_1565 z a m * D u) * w := by
    rw [hfu, D.leibniz, smul_eq_mul, smul_eq_mul]
    have e2 : aux_sym_1565 z a m * (u * D (∏ i, z i ^ a i) + (∏ i, z i ^ a i) * D u) =
        u * (aux_sym_1565 z a m * D (∏ i, z i ^ a i)) +
          (∏ i, z i ^ a i) * (aux_sym_1565 z a m * D u) := by
      ring
    rw [e2, h_step_21017, h_step_42874]
    field_simp
  rw [e]
  refine aux_mem_lem_508 (aux_mem_lem_245 (aux_mem_lem_508 ?_ hu) (aux_mem_lem_508 (aux_mem_lem_2411 hloc m)
    (aux_sym_9857 u hu))) hw
  exact aux_mem_lem_524 Y b q (natCast_mem _ _)

omit [CharZero k] in
private theorem prod_mem_lem_5 (hloc : kaehlerMvpolyFinsetDef Y₀ Y g d b₀ b q z a l) {h : K}
    (hh : h ∈ mvpolySubmoduleDef_6 Y₀ Y g d b₀ b) : h / ∏ i, z i ^ a i ∈ Y.aux_sym_5398 b q := by
  have hh' : h ∈ Submodule.span (Y.aux_sym_7565 b) (Set.range (mvpolyAevalDef_106 Y₀ g d b₀)) := hh
  clear hh
  induction hh' using Submodule.span_induction with
  | mem x hx => obtain ⟨l', rfl⟩ := hx; exact hloc.2.2.2.2 l'
  | zero => rw [zero_div]; exact aux_mem_lem_524 Y b q (zero_mem _)
  | add x w _ _ hx hw => rw [add_div]; exact aux_mem_lem_245 hx hw
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact aux_mem_lem_508 (aux_mem_lem_524 Y b q r.2) hx

omit [CharZero k] in
private theorem mem_of_derivation_lem_19 (E : Derivation k K K) (hE : ∀ y ∈ Y.aux_sym_7565 b, E y ∈ Y.aux_sym_7565 b)
    (hgen : ∀ l', E (mvpolyAevalDef_106 Y₀ g d b₀ l') ∈ mvpolySubmoduleDef_6 Y₀ Y g d b₀ b) :
    ∀ h ∈ mvpolySubmoduleDef_6 Y₀ Y g d b₀ b, E h ∈ mvpolySubmoduleDef_6 Y₀ Y g d b₀ b := by
  intro h hh
  have hh' : h ∈ Submodule.span (Y.aux_sym_7565 b) (Set.range (mvpolyAevalDef_106 Y₀ g d b₀)) := hh
  clear hh
  induction hh' using Submodule.span_induction with
  | mem x hx => obtain ⟨l', rfl⟩ := hx; exact hgen l'
  | zero => rw [map_zero]; exact zero_mem _
  | add x w _ _ hx hw => rw [map_add]; exact add_mem hx hw
  | smul r x hx' hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, E.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x]
    have hx'' : x ∈ mvpolySubmoduleDef_6 Y₀ Y g d b₀ b := hx'
    exact add_mem ((mvpolySubmoduleDef_6 Y₀ Y g d b₀ b).smul_mem r hx)
      ((mvpolySubmoduleDef_6 Y₀ Y g d b₀ b).smul_mem ⟨E r, hE r r.2⟩ hx'')

private theorem mem_of_derivation_lem_14 (hloc : kaehlerMvpolyFinsetDef Y₀ Y g d b₀ b q z a l) (E : Derivation k K K)
    (h_step_7328 : ∀ y ∈ Y.aux_sym_7565 b, E y ∈ Y.aux_sym_7565 b)
    (h_step_43513 : ∀ h ∈ mvpolySubmoduleDef_6 Y₀ Y g d b₀ b, E h ∈ mvpolySubmoduleDef_6 Y₀ Y g d b₀ b) (m : Fin n)
    (ham : 0 < a m) : E (z m) / z m ∈ Y.aux_sym_5398 b q := by
  classical
  have hz : ∀ i, z i ≠ 0 := fun i => (hloc.1 i).2.1
  have h_step_27609 : ∀ i, z i ∈ Y.aux_sym_5398 b q := fun i => (hloc.1 i).1
  have h_step_34371 : ∀ y ∈ Y.aux_sym_5398 b q, E y ∈ Y.aux_sym_5398 b q := fun y hy => mem_of_derivation_lem_51 E h_step_7328 hy
  have aux_sym_706 := aux_ne_zero_lem_313 hloc
  have hπ := prod_ne_zero_lem_7 hloc
  obtain ⟨w, hw, h_step_42874⟩ : ∃ w ∈ Y.aux_sym_5398 b q, ∏ i, z i ^ a i = w * mvpolyAevalDef_106 Y₀ g d b₀ l :=
    ⟨_, hloc.2.2.2.1, (div_mul_cancel₀ _ aux_sym_706).symm⟩
  have hfl : mvpolyAevalDef_106 Y₀ g d b₀ l ∈ mvpolySubmoduleDef_6 Y₀ Y g d b₀ b := Submodule.subset_span ⟨l, rfl⟩
  have h1 : E (∏ i, z i ^ a i) / ∏ i, z i ^ a i ∈ Y.aux_sym_5398 b q := by
    have e : E (∏ i, z i ^ a i) = E w * mvpolyAevalDef_106 Y₀ g d b₀ l + w * E (mvpolyAevalDef_106 Y₀ g d b₀ l) := by
      rw [h_step_42874, E.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have e2 : E (∏ i, z i ^ a i) / ∏ i, z i ^ a i = E w * (mvpolyAevalDef_106 Y₀ g d b₀ l / ∏ i, z i ^ a i) +
        w * (E (mvpolyAevalDef_106 Y₀ g d b₀ l) / ∏ i, z i ^ a i) := by
      rw [e]; ring
    rw [e2]
    exact aux_mem_lem_245 (aux_mem_lem_508 (h_step_34371 w hw) (hloc.2.2.2.2 l))
      (aux_mem_lem_508 hw (prod_mem_lem_5 hloc (h_step_43513 _ hfl)))
  rw [sum_prod_eq_of_derivation_lem_6 E hz a Finset.univ, mul_div_assoc, div_self hπ, mul_one] at h1
  have h_step_25143 : ∏ j ∈ Finset.univ.erase m, z j ∈ Y.aux_sym_5398 b q :=
    aux_iff_lem_529.mp (prod_mem fun j _ => aux_iff_lem_529.mpr (h_step_27609 j))
  have h2 := aux_mem_lem_508 h1 h_step_25143
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), add_mul, Finset.sum_mul] at h2
  have h3 : ∑ i ∈ Finset.univ.erase m, (a i : K) * (E (z i) / z i) *
      ∏ j ∈ Finset.univ.erase m, z j ∈ Y.aux_sym_5398 b q := by
    refine aux_iff_lem_529.mp (sum_mem fun i hi => aux_iff_lem_529.mpr ?_)
    have e : (a i : K) * (E (z i) / z i) * ∏ j ∈ Finset.univ.erase m, z j =
        (a i : K) * E (z i) * ∏ j ∈ (Finset.univ.erase m).erase i, z j := by
      rw [← Finset.mul_prod_erase _ _ hi]
      field_simp [hz i]
    rw [e]
    refine aux_mem_lem_508 (aux_mem_lem_508 (aux_mem_lem_524 Y b q (natCast_mem _ _))
      (h_step_34371 _ (h_step_27609 i))) ?_
    exact aux_iff_lem_529.mp (prod_mem fun j _ => aux_iff_lem_529.mpr (h_step_27609 j))
  have h4 : (a m : K) * E (z m) * (∏ j ∈ Finset.univ.erase m, z j) / z m ∈ Y.aux_sym_5398 b q := by
    have := aux_mem_lem_131 h2 h3
    convert this using 1
    field_simp [hz m]
    ring
  have h5 := (hloc.1 m).2.2 _ (aux_mem_lem_508 (aux_mem_lem_524 Y b q (natCast_mem _ _))
    (h_step_34371 _ (h_step_27609 m))) h4
  have ha0 : (a m : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ham.ne')
  have hinv : ((a m : K))⁻¹ ∈ Y.aux_sym_5398 b q := by
    refine aux_mem_lem_524 Y b q ?_
    rw [← map_natCast (algebraMap k K), ← map_inv₀]
    exact Subalgebra.algebraMap_mem _ _
  have := aux_mem_lem_508 hinv h5
  convert this using 1
  field_simp

theorem derivation_eq_lem_36 (hK : HasTrdeg2 k K n) (hloc : kaehlerMvpolyFinsetDef Y₀ Y g d b₀ b q z a l) :
    ∃ (D : Fin n → Derivation k K K) (v : Module.Basis (Fin (n + 1)) K (derivationDef_118 k K)),
      (∀ m i, D m (z i) = if i = m then 1 else 0) ∧
      (∀ m, ∀ w ∈ Y.aux_sym_5398 b q, D m w ∈ Y.aux_sym_5398 b q) ∧
      ⇑v = derivationDef_57 (aux_sym_1565 z a) D (Y.x b) ∧
      (∀ (E : Derivation k K K) (c : K), v.repr (E, c) 0 = c + E (Y.x b) / Y.x b ∧
        ∀ m : Fin n, v.repr (E, c) m.succ = E (z m) / aux_sym_1565 z a m) ∧
      (∀ m, ∃ t : Y.aux_sym_7565 b, t ∉ q.asIdeal ∧
        (t : K) • v m ∈ aux_sym_8051 Y b (mvpolySubmoduleDef_6 Y₀ Y g d b₀ b)) ∧
      ∀ w ∈ aux_sym_8051 Y b (mvpolySubmoduleDef_6 Y₀ Y g d b₀ b), ∀ m, v.repr w m ∈ Y.aux_sym_5398 b q := by
  classical
  obtain ⟨D, hD, aux_sym_9857, hsum⟩ := derivation_sum_eq_lem_5 hK hloc
  have hζ : ∀ m, aux_sym_1565 z a m ≠ 0 := fun m => by
    unfold aux_sym_1565
    split_ifs
    exacts [(hloc.1 m).2.1, one_ne_zero]
  obtain ⟨v, aux_sym_6589, h_step_24246⟩ := derivation_eq_of_sum_lem hζ hD hsum
  refine ⟨D, v, hD, aux_sym_9857, aux_sym_6589, h_step_24246, fun m => ?_, fun w hw m => ?_⟩
  · refine Fin.cases ?_ (fun m => ?_) m
    · refine ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
      rw [aux_sym_6589, derivationDef_57, Fin.cons_zero, OneMemClass.coe_one, one_smul]
      refine iff_of_submodule_lem_24.mpr ⟨fun _ _ => zero_mem _, fun _ _ => zero_mem _, ?_⟩
      simp only [Derivation.zero_apply, zero_div, add_zero]
      exact one_mem _
    · obtain ⟨t₁, ht₁, h₁⟩ := aux_mem_lem_2699 (q := q)
        (fun i : Fin (Y.M + 1) => aux_sym_1565 z a m * D m (Y.x i / Y.x b))
        (fun i => aux_mem_lem_508 (aux_mem_lem_2411 hloc m)
          (aux_sym_9857 m _ (aux_mem_lem_524 Y b q (aux_mem_lem_2352 Y b i))))
      obtain ⟨t₂, ht₂, h₂⟩ := aux_mem_lem_2699 (q := q)
        (fun l' : Fin s => aux_sym_1565 z a m * D m (mvpolyAevalDef_106 Y₀ g d b₀ l') / mvpolyAevalDef_106 Y₀ g d b₀ l)
        (mem_of_derivation_lem_40 hloc (D m) m (hD m) (aux_sym_9857 m))
      refine ⟨t₁ * t₂, aux_lem_10593 ht₁ ht₂, ?_⟩
      have hE : ∀ y ∈ Y.aux_sym_7565 b,
          (((t₁ * t₂ : Y.aux_sym_7565 b) : K) • aux_sym_1565 z a m • D m) y ∈ Y.aux_sym_7565 b := by
        refine mem_of_derivation_lem_53 _ fun i => ?_
        have e : (((t₁ * t₂ : Y.aux_sym_7565 b) : K) • aux_sym_1565 z a m • D m) (Y.x i / Y.x b) =
            (t₂ : K) * ((t₁ : K) * (aux_sym_1565 z a m * D m (Y.x i / Y.x b))) := by
          simp only [Derivation.smul_apply, smul_eq_mul, MulMemClass.coe_mul]; ring
        rw [e]
        exact mul_mem t₂.2 (h₁ i)
      have aux_sym_706 := aux_ne_zero_lem_313 hloc
      rw [aux_sym_6589, derivationDef_57, Fin.cons_succ, Prod.smul_mk]
      refine iff_of_submodule_lem_24.mpr ⟨hE, mem_of_derivation_lem_19 _ hE fun l' => ?_, ?_⟩
      · have e : (((t₁ * t₂ : Y.aux_sym_7565 b) : K) • aux_sym_1565 z a m • D m) (mvpolyAevalDef_106 Y₀ g d b₀ l') =
            ((t₁ : K) * ((t₂ : K) * (aux_sym_1565 z a m * D m (mvpolyAevalDef_106 Y₀ g d b₀ l') /
              mvpolyAevalDef_106 Y₀ g d b₀ l))) * mvpolyAevalDef_106 Y₀ g d b₀ l := by
          simp only [Derivation.smul_apply, smul_eq_mul, MulMemClass.coe_mul]
          field_simp
        rw [e]
        exact (mvpolySubmoduleDef_6 Y₀ Y g d b₀ b).smul_mem ⟨_, mul_mem t₁.2 (h₂ l')⟩
          (Submodule.subset_span ⟨l, rfl⟩)
      · have e : ((t₁ * t₂ : Y.aux_sym_7565 b) : K) • -(aux_sym_1565 z a m * D m (Y.x b) / Y.x b) +
            (((t₁ * t₂ : Y.aux_sym_7565 b) : K) • aux_sym_1565 z a m • D m) (Y.x b) / Y.x b = 0 := by
          simp only [Derivation.smul_apply, smul_eq_mul]; ring
        rw [e]
        exact zero_mem _
  · obtain ⟨E, c⟩ := w
    obtain ⟨h_step_7328, h_step_43513, h_step_50981⟩ := iff_of_submodule_lem_24.mp hw
    refine Fin.cases ?_ (fun m => ?_) m
    · rw [(h_step_24246 E c).1]
      exact aux_mem_lem_524 Y b q h_step_50981
    · rw [(h_step_24246 E c).2 m]
      unfold aux_sym_1565
      split_ifs with ham
      · exact mem_of_derivation_lem_14 hloc E h_step_7328 h_step_43513 m ham
      · rw [div_one]
        exact mem_of_derivation_lem_51 E h_step_7328 (hloc.1 m).1

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712
