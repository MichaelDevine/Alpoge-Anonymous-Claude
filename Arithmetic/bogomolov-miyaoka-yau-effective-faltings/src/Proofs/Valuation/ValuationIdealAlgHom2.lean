import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs3936

open aux_sym_5167.V.aux_sym_956

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aux_lem_17530 {p m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : PluriFormInternal L K p m}
    (hω : auxDef_11757 L p m S ω) : auxDef_11757 L p m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

theorem aux_eq_lem_5270 (m p : ℕ) (a f : K) (τ : Fin p → K) :
    aux_sym_215 m (a • wedgeD_2 L p τ) f = aux_decl_196 L m τ (f * a ^ m) := by
  simp only [aux_sym_215, aux_decl_196]
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => ⋀[K]^p Ω[K⁄L])).map_smul_univ
    (fun _ => a) (fun _ => wedgeD_2 L p τ)
  rw [h, smul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem aux_lem_3533 (X : AuxNs400 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.aux_sym_7565 b)) :
    (X.aux_sym_7565 b : Set K) ⊆ X.aux_sym_5398 b q := fun y hy =>
  ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hy⟩

theorem aux_lem_2652 (X : AuxNs400 L K) (b : Fin (X.M + 1)) {q q' : PrimeSpectrum (X.aux_sym_7565 b)}
    (hle : q.asIdeal ≤ q'.asIdeal) : X.aux_sym_5398 b q' ⊆ X.aux_sym_5398 b q := by
  rintro y ⟨s, hs, h⟩
  exact ⟨s, fun h' => hs (hle h'), h⟩

theorem aux_sym_5673 {n : ℕ} (X : AuxNs400 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.aux_sym_7565 b))
    (z : Fin n → K) (hz : aux_decl_369 (X.aux_sym_5398 b q) z = aux_decl_313 X b q) (i : Fin n) :
    z i ∈ X.aux_sym_5398 b q := by
  have hmem : z i ∈ aux_decl_369 (X.aux_sym_5398 b q) z := by
    refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact aux_lem_3533 X b q (one_mem _)
      · exact aux_lem_3533 X b q (zero_mem _)
    · simp
  rw [hz] at hmem
  obtain ⟨s, a, hs, -, h⟩ := hmem
  exact ⟨s, hs, h ▸ a.2⟩

theorem aux_lem_26054 {p m : ℕ} (X : AuxNs400 L K) (O : ValuationSubring K)
    {ω : PluriFormInternal L K p m} (hω : auxDef_11757 L p m (O : Set K) ω) :
    (AuxNs4000.empty X).AuxNs19 O ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  set z' : Fin t → Fin m → Fin p → K := fun a e i =>
    if O.valuation (z a e i) = 1 then z a e i else z a e i + 1 with h_step_34876
  have hz' : ∀ a e i, O.valuation (z' a e i) = 1 := by
    intro a e i
    simp only [h_step_34876]
    split_ifs with h
    · exact h
    · have hle : O.valuation (z a e i) ≤ 1 := (O.valuation_le_one_iff _).mpr (hz a e i)
      have hlt : O.valuation (z a e i) < O.valuation (1 : K) := by
        rw [map_one]; exact lt_of_le_of_ne hle h
      rw [Valuation.map_add_eq_of_lt_right _ hlt, map_one]
  have hw : ∀ a e, wedgeD_2 L p (z' a e) = wedgeD_2 L p (z a e) := by
    intro a e
    simp only [wedgeD_2]
    congr 1
    funext i
    simp only [h_step_34876]
    split_ifs
    · rfl
    · simp
  have aux_sym_8036 : ∀ a, (∏ e, ∏ i, z' a e i) ≠ 0 := by
    intro a
    refine Finset.prod_ne_zero_iff.mpr fun e _ => Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    intro h0
    have := hz' a e i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  refine ⟨t, fun a => c a * ∏ e, ∏ i, z' a e i, z', fun _ _ _ => none, ?_, ?_, ?_⟩
  · intro a e i
    exact hz' a e i
  · intro a
    have h1 : O.valuation (c a) ≤ 1 := (O.valuation_le_one_iff _).mpr (hc a)
    simp only [Option.elim, pow_zero, Finset.prod_const_one]
    show O.valuation (c a * ∏ e, ∏ i, z' a e i) ^ 1 ≤ 1
    rw [pow_one, map_mul, map_prod]
    simp only [map_prod, hz', Finset.prod_const_one, mul_one]
    exact h1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_cancel_right₀ _ (aux_sym_8036 a)]
    congr 2
    funext e
    exact (hw a e).symm

theorem of_option_lem_35 {n p m : ℕ} (X : AuxNs400 L K) (b : Fin (X.M + 1))
    (q : PrimeSpectrum (X.aux_sym_7565 b)) (z : Fin n → K)
    (ι : Fin (AuxNs4000.empty X).count → Option (Fin n))
    (ω : PluriFormInternal L K p m) (aux_sym_5150 : AuxNs4806 (AuxNs4000.empty X) b q z ι)
    (ht : cardOptionSumDef_3 (AuxNs4000.empty X) (X.aux_sym_5398 b q) z ι ω) :
    auxDef_11757 L p m (X.aux_sym_5398 b q) ω := by
  obtain ⟨c, hc, rfl⟩ := ht
  have h1 : ∀ g : Fin (AuxNs4000.empty X).count → K, ∏ j, g j = 1 :=
    fun g => Fin.prod_univ_zero g
  let e := Fintype.equivFin (Fin m → Fin p → Fin n)
  refine ⟨Fintype.card (Fin m → Fin p → Fin n), fun k => c (e.symm k),
    fun k f i => z (e.symm k f i), fun k => hc _,
    fun k f i => aux_sym_5673 X b q z aux_sym_5150.parameters _, ?_⟩
  refine (e.symm.sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1, div_one]
  rfl

end AuxNs3936

theorem AuxNs3936 : auxDef_12286 := by
  intro h_step_20385 h_step_19766 h_step_6354 h_step_49036 h_step_5478 h_step_14129 hLog L K _ _ _ _ X hX
  have : CharZero L := (algebraMap L ℂ).charZero
  have aux_sym_8036 : Nonempty (aux_sym_5167.V.aux_sym_956.AuxNs400 L K) := ⟨X⟩
  obtain ⟨n, hn⟩ := h_step_19766 L K aux_sym_8036
  rw [(h_step_5478 L K aux_sym_8036).1]
  constructor
  · rintro hno ⟨p, m, ω, f, hp, hind, hreg⟩
    apply hno
    have aux_sym_5417 : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
        sumProdDef_2 O (aux_sym_215 m ω (f i)) := by
      intro i O hO
      obtain ⟨b, q, -, hsub⟩ := h_step_6354 L K X O hO
      exact (hLog L K p m O _).1 (AuxNs3936.aux_lem_17530 hsub (hreg i b q))
    obtain ⟨a, rfl⟩ := h_step_14129 L K p m ω f aux_sym_8036 hind aux_sym_5417
    refine ⟨p, m, fun i => f i.succ / f 0, fun i => f i * a ^ m, hp, ?_, ?_⟩
    · simpa only [AuxNs3936.aux_eq_lem_5270] using hind
    · intro i O hO
      obtain ⟨b, q, -, hsub⟩ := h_step_6354 L K X O hO
      rw [← AuxNs3936.aux_eq_lem_5270]
      exact AuxNs3936.aux_lem_17530 hsub (hreg i b q)
  · rintro hno ⟨p, m, τ, f, hp, hind, hreg⟩
    apply hno
    have h_step_23817 : (AuxNs4000.empty X).algHomDef_213 m τ f :=
      ⟨hp, hind, fun i O hO => AuxNs3936.aux_lem_26054 X O (hreg i O hO)⟩
    have htf := (h_step_49036 L K X (AuxNs4000.empty X) n p m τ f (aux_lem_24137 h_step_20385 hn hX)).2 h_step_23817
    refine ⟨p, m, aux_sym_5167.V.aux_sym_956.wedgeD_2 L p τ, f, hp, hind, fun i b q => ?_⟩
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    obtain ⟨z, ι, aux_sym_5150, ht⟩ := htf.2.2 i b ⟨M, hM.isPrime⟩ hM
    exact AuxNs3936.aux_lem_17530
      (AuxNs3936.aux_lem_2652 X b (q' := ⟨M, hM.isPrime⟩) hle)
      (AuxNs3936.of_option_lem_35 X b _ z ι _ aux_sym_5150 ht)

end aux_sym_5167.AuxNs4944
