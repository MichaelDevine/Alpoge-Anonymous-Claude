module

public import Proofs.MvPolynomial.MvpolyAeval8
public import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix50
public import Proofs.MvPolynomial.MvpolyMatrixDetEq45

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956

open AuxNs722

open MvPolynomial Encodable aux_sym_5167.V.aux_sym_7037

def auxDef_8043 {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ)
    (v : (j : Fin J) → Fin (f j) → K × K) (d : ℕ) : K :=
  if hj : d / (2 * G) < J then
    if hk : d % (2 * G) / 2 < f ⟨d / (2 * G), hj⟩ then
      if d % 2 = 0 then (v ⟨_, hj⟩ ⟨_, hk⟩).1 else (v ⟨_, hj⟩ ⟨_, hk⟩).2
    else 1
  else 1

lemma aux_eq_zero_lem_37 {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ)
    (v : (j : Fin J) → Fin (f j) → K × K) (d j : ℕ) (hj : j < J) (k : ℕ) (hk : k < f ⟨j, hj⟩)
    (h1 : d / (2 * G) = j) (h2 : d % (2 * G) / 2 = k) :
    auxDef_8043 G J f v d = if d % 2 = 0 then (v ⟨j, hj⟩ ⟨k, hk⟩).1 else (v ⟨j, hj⟩ ⟨k, hk⟩).2 := by
  subst h1 h2
  simp only [auxDef_8043, hj, hk, dite_true]

lemma aux_eq_lem_11884 {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ) (hf : ∀ j, f j ≤ G)
    (v : (j : Fin J) → Fin (f j) → K × K) (j : Fin J) (k : Fin (f j)) :
    auxDef_8043 G J f v (2 * G * j + 2 * k) = (v j k).1 ∧
      auxDef_8043 G J f v (2 * G * j + 2 * k + 1) = (v j k).2 := by
  have hk : (k : ℕ) < G := lt_of_lt_of_le k.2 (hf j)
  have hG : 0 < 2 * G := by omega
  have hd : ∀ e < 2, (2 * G * j + (2 * k + e)) / (2 * G) = j ∧
      (2 * G * j + (2 * k + e)) % (2 * G) / 2 = k ∧ (2 * G * j + (2 * k + e)) % 2 = e := by
    intro e he
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hG, Nat.div_eq_of_lt (by omega), zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.add_comm, mul_assoc, Nat.add_mul_mod_self_left]
      omega
  obtain ⟨aux_sym_3145, h_step_32407, h_step_12017⟩ := hd 0 (by norm_num)
  obtain ⟨h_step_11541, h12, h13⟩ := hd 1 (by norm_num)
  rw [Nat.add_zero] at aux_sym_3145 h_step_32407 h_step_12017
  rw [← Nat.add_assoc] at h_step_11541 h12 h13
  constructor
  · rw [aux_eq_zero_lem_37 G J f v _ j j.2 k k.2 aux_sym_3145 h_step_32407]
    simp [h_step_12017]
  · rw [aux_eq_zero_lem_37 G J f v _ j j.2 k k.2 h_step_11541 h12]
    simp [h13]

lemma aux_le_lem_5688 {G J j m : ℕ} (hj : j < J) (hm : m ≤ G) : 2 * G * j + 2 * m ≤ 2 * G * J := by
  have h := Nat.mul_le_mul_left (2 * G) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at h
  omega

lemma list_eq_lem_5 {α β : Type} (p : β → α → Bool) (Q : β → Prop) (l : List α)
    (h : ∀ x ∈ l, ∃ y, p y x = true ∧ Q y) :
    ∃ aux_sym_7479 : List β, aux_sym_7479.length = l.length ∧ (aux_sym_7479.zip l).all (fun q => p q.1 q.2) = true ∧
      ∀ y ∈ aux_sym_7479, Q y := by
  induction l with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨y, hy, hQ⟩ := h x List.mem_cons_self
    obtain ⟨aux_sym_7479, hlen, aux_sym_3246, hQs⟩ := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    refine ⟨y :: aux_sym_7479, by simp [hlen], by simp [hy, aux_sym_3246], ?_⟩
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hQ
    · exact hQs z hz

lemma aeval_eq_zero_of_list_lem (hL : mvpolyCoeffMultisetDef) {K : Type} [Field K] [CharZero K] (a B : ℕ)
    (ζ : ℕ → K) (aux_sym_2594 : List (List ℕ)) (h_step_13424 : a ≤ B)
    (hpos : ∀ (i : ℕ) (hi : i < aux_sym_2594.length), ∀ m ∈ aux_sym_2594[i], a ≤ m ∧ m < B ∧ ζ m ≠ 0)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ (i : ℕ) (hi : i < aux_sym_2594.length), ∀ m ∈ aux_sym_2594[i], (ζ m)⁻¹ ∈ O) :
    ∀ ch ∈ aux_sym_2594.sections, ∃ c : AuxNs44 × AuxNs44,
      (c.1.auxDef_159 a && c.2.listDef_72 a ch && c.2.all fun m => m.2.any (a ≤ ·)) = true ∧
        mvpolyDef_34 (c.1.aux_sym_60 c.2) ∈ supported ℤ (Set.Iio B) ∧
          aeval ζ (mvpolyDef_34 (c.1.aux_sym_60 c.2)) = 0 := by
  intro ch hch
  have hF := List.mem_sections.1 hch
  have hlen : ch.length = aux_sym_2594.length := hF.length_eq
  have hmem : ∀ (i : ℕ) (hi : i < ch.length), ch[i] ∈ aux_sym_2594[i] := fun i hi => by
    simpa using hF.get hi (by omega)
  have aux_sym_7917 : ∀ i ∈ ch, a ≤ i ∧ i < B := by
    intro i hi
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hi
    obtain ⟨h1, h2, -⟩ := hpos i' (by omega) _ (hmem i' hi')
    exact ⟨h1, h2⟩
  have hcov' : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ j : Fin ch.length, (ζ ch[j])⁻¹ ∈ O := by
    intro O hO
    obtain ⟨i, hi, h⟩ := hcov O hO
    exact ⟨⟨i, by omega⟩, h _ (hmem i (by omega))⟩
  have hxz : ∀ j : Fin ch.length, (ζ ch[j])⁻¹ * ζ ch[j] = 1 := fun j =>
    inv_mul_cancel₀ (hpos j (by omega) _ (hmem j j.2)).2.2
  obtain ⟨e, P, he, h_step_32599, h_step_1237, hsupp, aux_sym_1515⟩ :=
    aeval_eq_zero_of_list_lem_3 hL a B ζ ch aux_sym_7917 h_step_13424 (fun j => (ζ ch[j])⁻¹) hxz hcov'
  exact ⟨(e, P), by simp [he, h_step_32599, h_step_1237], hsupp, aux_sym_1515⟩

theorem aux_lem_14549 : auxDef_7372 := by
  intro hL K _ _ a n ξ W hWs h_step_30850 aux_sym_5181 h_step_43002 J A hA
  classical
  have aux_sym_9549 : ∀ j, ∃ C' : AuxNs4495 (fun i : Fin a => ξ i) n, AuxNs5448 (A j) C' ∧
      ∀ t : Fin (a + n + 1), ∃ i j k, C'.x j * ξ t = C'.x i - C'.x k :=
    fun j => aux_eq_lem_8681 (A j) (fun t : Fin (a + n + 1) => ξ t)
  choose C h_step_1844 h_step_53076 using aux_sym_9549
  set G := Finset.univ.sup fun j => n + (C j).s with h_step_15761
  have hG : ∀ j, n + (C j).s ≤ G := fun j =>
    Finset.le_sup (f := fun j => n + (C j).s) (Finset.mem_univ j)
  set L := 2 * G * J with h_step_47527
  set v : (j : Fin J) → Fin (n + (C j).s) → K × K := fun j k =>
    ((C j).x (finSumFinEquiv.symm k), ((C j).x (finSumFinEquiv.symm k))⁻¹) with aux_sym_6589
  set κ : ℕ → K := auxDef_8043 G J (fun j => n + (C j).s) v with hκ
  set ζ : ℕ → K := fun t => if t ≤ a + n then ξ t else κ (t - (a + n + 1)) with hζ
  have h_step_20890 : ∀ t ≤ a + n, ζ t = ξ t := fun t ht => by simp [hζ, ht]
  have h_step_33852 : ∀ d, ζ (a + n + 1 + d) = κ d := fun d => by
    have h : ¬ a + n + 1 + d ≤ a + n := by omega
    simp only [hζ, h, ite_false]
    congr 1
    omega
  have h_step_43093 : ∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ζ f = aeval ξ f := fun f hf =>
    aeval_eq_of_mvpoly_lem_22 ζ ξ (fun t ht => h_step_20890 t (by simp only [Set.mem_Iio] at ht; omega))
      f hf
  have h_step_36376 : ∀ f ∈ supported ℤ (Set.Iio (a + n)), aeval ζ f = aeval ξ f := fun f hf =>
    h_step_43093 f (supported_mono (Set.Iio_subset_Iio (Nat.le_succ _)) hf)
  have h_step_32090 : ∀ (j : Fin J) (k : Fin (n + (C j).s)),
      ζ (a + n + 1 + 2 * G * j + 2 * k) = (C j).x (finSumFinEquiv.symm k) ∧
        ζ (a + n + 1 + 2 * G * j + 2 * k + 1) = ((C j).x (finSumFinEquiv.symm k))⁻¹ := by
    intro j k
    obtain ⟨h1, h2⟩ := aux_eq_lem_11884 G J (fun j => n + (C j).s) hG v j k
    have e1 : a + n + 1 + 2 * G * j + 2 * k = a + n + 1 + (2 * G * j + 2 * k) := by ring
    have e2 : a + n + 1 + 2 * G * j + 2 * k + 1 = a + n + 1 + (2 * G * j + 2 * k + 1) := by ring
    rw [e2, e1, h_step_33852, h_step_33852]
    exact ⟨h1, h2⟩
  obtain ⟨aux_sym_3954, h_step_37944, h_step_50403⟩ := eq_of_mvpoly_list_lem_3 hL W (a + n + 1) [] fun i hi =>
    Or.inl (by simpa using mem_supported.1 hWs hi)
  choose D p hD hp h_step_14463 h_step_13365 using h_step_43002
  set fr : List (AuxNs44 × AuxNs44) :=
    List.ofFn fun d : Fin L => (mvpolyDef_113 hL (D (κ d)), mvpolyDef_113 hL (p (κ d))) with hfr
  have h_step_52213 : fr.length = L := List.length_ofFn
  have h_step_53763 : ∀ d : Fin fr.length, fr[d] = (mvpolyDef_113 hL (D (κ d)), mvpolyDef_113 hL (p (κ d))) :=
    fun d => by simp [hfr]
  have h_step_55181 : ∀ d : Fin fr.length, mvpolyDef_34 fr[d].1 = D (κ d) := fun d => by
    rw [h_step_53763, eq_of_mvpoly_lem_85]
  have h_step_15013 : ∀ d : Fin fr.length, mvpolyDef_34 fr[d].2 = p (κ d) := fun d => by
    rw [h_step_53763, eq_of_mvpoly_lem_85]
  have hD' : ∀ d : Fin fr.length, mvpolyDef_34 fr[d].1 ∈ supported ℤ (Set.Iio (a + n)) := fun d => by
    rw [h_step_55181]; exact hD _
  have hp' : ∀ d : Fin fr.length, mvpolyDef_34 fr[d].2 ∈ supported ℤ (Set.Iio (a + n + 1)) :=
    fun d => by rw [h_step_15013]; exact hp _
  have h_step_19052 : ∀ d : Fin fr.length, aeval ζ (mvpolyDef_34 fr[d].1) ≠ 0 := fun d => by
    rw [h_step_55181, h_step_36376 _ (hD _)]; exact h_step_14463 _
  have h_step_33352 : ∀ d : Fin fr.length,
      aeval ζ (mvpolyDef_34 fr[d].1) * ζ (a + n + 1 + d) = aeval ζ (mvpolyDef_34 fr[d].2) := fun d => by
    rw [h_step_55181, h_step_15013, h_step_36376 _ (hD _), h_step_43093 _ (hp _), h_step_33852]
    exact h_step_13365 _
  have h_step_2591 : aeval ζ (mvpolyDef_34 aux_sym_3954) = 0 := by rw [h_step_37944, h_step_43093 _ hWs]; exact h_step_30850
  have h_step_42838 : ∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ζ f = 0 → mvpolyDef_34 aux_sym_3954 ∣ f :=
    fun f hf h0 => by rw [h_step_37944]; exact aux_sym_5181 f hf (by rw [← h_step_43093 f hf]; exact h0)
  have hy : ∀ i : Fin a, ζ i = (fun i : Fin a => ξ i) i := fun i => h_step_20890 i (by omega)
  have h_step_206 : ∀ j : Fin J, ∃ CC : AuxNs4737, CC.aux_sym_1281 = (List.finRange (n + (C j).s)).map
        (fun k : Fin (n + (C j).s) => a + n + 1 + 2 * G * j + 2 * (k : ℕ)) ∧
      CC.aux_sym_16 a (a + n) = true ∧ ∀ q ∈ CC.listDef_88,
        mvpolyDef_34 q ∈ supported ℤ (Set.Iio (a + n + 1 + 2 * G * j + 2 * (n + (C j).s))) ∧
          aeval ζ (mvpolyDef_34 q) = 0 := by
    intro j
    refine list_aeval_eq_zero_lem hL a n (a + n + 1 + 2 * G * j) ζ _ hy (C j) (by omega) ?_ ?_ ?_
    · intro i
      rw [aux_eq_lem_15427]
      have := (h_step_32090 j (finSumFinEquiv i)).1
      rwa [Equiv.symm_apply_apply] at this
    · intro i
      rw [aux_eq_lem_15427]
      have := (h_step_32090 j (finSumFinEquiv i)).2
      rwa [Equiv.symm_apply_apply] at this
    · intro t
      rw [h_step_20890 t (by omega)]
      exact h_step_53076 j t
  choose CC h_step_34642 h_step_1899 h_step_1056 using h_step_206
  set aux_sym_2594 : List (List ℕ) := (List.ofFn CC).map fun C => C.aux_sym_1281.map (· + 1) with h_step_15425
  have h_step_35180 : aux_sym_2594.length = J := by simp [h_step_15425]
  have h_step_6271 : ∀ (i : ℕ) (hi : i < aux_sym_2594.length), ∀ m ∈ aux_sym_2594[i],
      ∃ k : Fin (n + (C ⟨i, h_step_35180 ▸ hi⟩).s), m = a + n + 1 + 2 * G * i + 2 * k + 1 := by
    intro i hi m hm
    simp only [h_step_15425, List.getElem_map, List.getElem_ofFn, h_step_34642, List.map_map, List.mem_map,
      List.mem_finRange, true_and, Function.comp_apply] at hm
    obtain ⟨k, rfl⟩ := hm
    exact ⟨k, rfl⟩
  have h_step_33141 : ∀ (i : ℕ) (hi : i < aux_sym_2594.length), ∀ m ∈ aux_sym_2594[i],
      a ≤ m ∧ m < a + n + 1 + fr.length ∧ ζ m ≠ 0 := by
    intro i hi m hm
    obtain ⟨k, rfl⟩ := h_step_6271 i hi m hm
    have h1 := aux_le_lem_5688 (G := G) (h_step_35180 ▸ hi) (hG ⟨i, h_step_35180 ▸ hi⟩)
    have h2 := k.2
    have h3 := (h_step_32090 ⟨i, h_step_35180 ▸ hi⟩ k).2
    refine ⟨by omega, by rw [h_step_52213]; omega, ?_⟩
    rw [h3]
    exact inv_ne_zero ((C _).ne _)
  have h_step_16975 : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ (i : ℕ) (hi : i < aux_sym_2594.length), ∀ m ∈ aux_sym_2594[i], (ζ m)⁻¹ ∈ O := by
    intro O hO
    have h_step_27837 : ∀ c ∈ gen (fun i : Fin a => ξ i), c ∈ O := by
      have : (fun i : Fin a => ζ i) = fun i : Fin a => ξ i := funext hy
      rwa [this] at hO
    obtain ⟨aux_sym_3336, hj0⟩ := hA O h_step_27837
    have hC := (h_step_1844 aux_sym_3336).2 O h_step_27837 hj0
    refine ⟨aux_sym_3336, by omega, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := h_step_6271 aux_sym_3336 (by omega) m hm
    rw [(h_step_32090 ⟨aux_sym_3336, by omega⟩ k).2, inv_inv]
    exact hC _
  have h_step_43947 := aeval_eq_zero_of_list_lem hL a (a + n + 1 + fr.length) ζ aux_sym_2594 (by omega) h_step_33141 h_step_16975
  obtain ⟨aux_sym_7120, h_step_17967, h_step_45196, h_step_25051⟩ := list_eq_lem_5
    (fun (c : AuxNs44 × AuxNs44) (ch : List ℕ) =>
      c.1.auxDef_159 a && c.2.listDef_72 a ch && c.2.all fun m => m.2.any (a ≤ ·))
    (fun c => mvpolyDef_34 (c.1.aux_sym_60 c.2) ∈ supported ℤ (Set.Iio (a + n + 1 + fr.length)) ∧
      aeval ζ (mvpolyDef_34 (c.1.aux_sym_60 c.2)) = 0) aux_sym_2594.sections h_step_43947
  have h_step_38281 : ∀ q ∈ AuxNs5049.listDef_88 (aux_sym_3954, fr, List.ofFn CC, aux_sym_7120, []),
      mvpolyDef_34 q ∈ supported ℤ (Set.Iio (a + n + 1 + fr.length)) ∧ aeval ζ (mvpolyDef_34 q) = 0 := by
    intro q hq
    simp only [AuxNs5049.listDef_88, List.mem_append, List.mem_flatMap, List.mem_ofFn,
      List.mem_map] at hq
    rcases hq with ⟨h_step_36080, ⟨j, rfl⟩, h_step_12684⟩ | ⟨c, hc, rfl⟩
    · obtain ⟨h1, h2⟩ := h_step_1056 j q h_step_12684
      refine ⟨supported_mono (Set.Iio_subset_Iio ?_) h1, h2⟩
      have := aux_le_lem_5688 (G := G) j.2 (hG j)
      rw [h_step_52213]
      omega
    · exact h_step_25051 c hc
  obtain ⟨h_step_44785, h_step_44995, h_step_53846⟩ := list_eq_lem_16
    (fun (cert : AuxNs44 × List AuxNs44) q => cert.1.auxDef_159 (a + n) &&
      ((cert.1.mul q).aux_sym_60
        (AuxNs44.aux_decl_262 cert.2 (AuxNs5049.equations (aux_sym_3954, fr, [], [], []) (a + n)))).auxDef_130)
    (AuxNs5049.listDef_88 (aux_sym_3954, fr, List.ofFn CC, aux_sym_7120, [])) fun q hq => by
      obtain ⟨h1, h2⟩ := h_step_38281 q hq
      obtain ⟨cert, hc1, aux_sym_514⟩ := list_eq_of_aeval_lem hL (a + n) ζ aux_sym_3954 fr hD' hp' h_step_19052 h_step_2591 h_step_33352 h_step_42838
        q h1 h2
      exact ⟨cert, by simp [hc1, aux_sym_514]⟩
  refine ⟨(aux_sym_3954, fr, List.ofFn CC, aux_sym_7120, h_step_44785), h_step_37944, ?_⟩
  simp only [AuxNs5049.check, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨h_step_50403, ?_⟩, ?_⟩, h_step_17967⟩, h_step_45196⟩, h_step_44995⟩, h_step_53846⟩
  · rw [List.all_eq_true]
    intro d hd
    obtain ⟨d, rfl⟩ := List.mem_ofFn.1 hd
    simp only [Bool.and_eq_true]
    refine ⟨?_, eq_of_mvpoly_list_lem_2 hL _ _ _ fun i hi => Or.inl (by simpa using mem_supported.1 (hp _) hi)⟩
    simp only [AuxNs44.auxDef_159, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨eq_of_mvpoly_list_lem_2 hL _ _ _ fun i hi => Or.inl (by simpa using mem_supported.1 (hD _) hi), ?_⟩
    have : ¬ (mvpolyDef_113 hL (D (κ d))).auxDef_130 = true := by
      rw [aux_iff_lem_2060 hL, eq_of_mvpoly_lem_85]
      intro h0
      exact h_step_14463 _ (by rw [h0, map_zero])
    simpa using this
  · rw [List.all_eq_true]
    intro C' hC'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hC'
    exact h_step_1899 j


end aux_sym_5167.V.aux_sym_956
