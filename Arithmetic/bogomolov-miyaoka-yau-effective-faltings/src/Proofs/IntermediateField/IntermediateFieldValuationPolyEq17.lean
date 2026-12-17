import Proofs.IntermediateField.IntermediateFieldPolyTraceEq2

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs6452
open aux_sym_6463.V Polynomial Module IntermediateField IsLocalRing

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L]

theorem aux_eq_lem_16470 {X : Type} (D : X →₀ ℤ) (x : X) : D⁺ x = max (D x) 0 := by
  rw [posPart_def, Finsupp.sup_apply]; rfl

theorem aux_eq_lem_3909 {X : Type} (D : X →₀ ℤ) (x : X) : D⁻ x = max (-D x) 0 := by
  rw [negPart_def, Finsupp.sup_apply]; rfl

theorem aux_decl_760 (h : AuxStruct49) {t : L} (ht : Transcendental K t) (S : Finset (aux_sym_360 K L)) (a : aux_sym_360 K L → K) :
    ∃ y : L, ∀ P : aux_sym_360 K L, P.1 t ≤ 1 → P.1 y ≤ 1 ∧ (P ∈ S → P.1 (y - algebraMap K L (a P)) < 1) := by
  classical
  have := aux_lem_9664 ht
  have hj := (h.aux_sym_5969 K L).2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * aux_sym_2928 K L + S.card := ⟨_, rfl⟩
  have hd : (1 : ℤ) ≤ (aux_sym_3308 K t)⁻.degree := by
    rw [finrank_eq_lem_58 ht]
    exact_mod_cast Module.finrank_pos
  have hS : ∀ P, (∑ R ∈ S, aux_sym_283 R : aux_sym_4569 K L) P = if P ∈ S then 1 else 0 := fun P => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  obtain ⟨x, hx, hx'⟩ := hj (n • (aux_sym_3308 K t)⁻) (n • (aux_sym_3308 K t)⁻ - ∑ R ∈ S, aux_sym_283 R)
    (sub_le_self _ (Finsupp.le_def.2 fun P => by rw [hS]; split_ifs <;> simp))
    (by
      simp only [map_sub, map_nsmul, map_sum, Finsupp.degree_single, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (n : ℤ) = 2 * aux_sym_2928 K L + S.card := by exact_mod_cast hn
      nlinarith [Int.natCast_nonneg n])
    (fun P => algebraMap K L (a P)) (fun P => (alg_hom_le_lem_19 P _).trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, Finsupp.smul_apply, aux_eq_lem_3909]
      exact nsmul_nonneg (le_max_right _ _) n))
  refine ⟨x, fun P hP => ?_⟩
  have h0 : (n • (aux_sym_3308 K t)⁻) P = 0 := by
    rw [Finsupp.smul_apply, aux_eq_lem_3909, aux_eq_lem_1001, max_eq_right (neg_nonpos.2 ((P.aux_lem_29087 t).2 hP)), smul_zero]
  refine ⟨by simpa [h0] using exp_iff_lem_10.1 hx P, fun h_step_32314 => ?_⟩
  have h1 : P.1 (algebraMap K L (a P) - x) ≤ WithZero.exp ((n • (aux_sym_3308 K t)⁻ - ∑ R ∈ S, aux_sym_283 R : aux_sym_4569 K L) P) := hx' P
  rw [Finsupp.sub_apply, h0, hS, ite_eq_left h_step_32314, Valuation.map_sub_swap] at h1
  refine h1.trans_lt ?_
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

omit [CharZero K] in
theorem finrank_card_iff_lem {t : L} (ht : Transcendental K t) (h1 : ∀ P : aux_sym_360 K L, |P.aux_sym_61 t| ≤ 1) :
    (aux_sym_3308 K t)⁺.support.card = finrank K⟮t⟯ L ∧ ∀ P, P ∈ (aux_sym_3308 K t)⁺.support ↔ P.1 t < 1 := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  have hm : ∀ P, P ∈ (aux_sym_3308 K t)⁺.support ↔ 0 < P.aux_sym_61 t := fun P => by
    rw [Finsupp.mem_support_iff, aux_eq_lem_16470, aux_eq_lem_1001]
    omega
  refine ⟨?_, fun P => (hm P).trans (P.aux_lem_281 t0)⟩
  have e := finrank_eq_lem_89 ht
  rw [Finsupp.degree_apply, Finset.sum_congr rfl (g := fun _ => 1) fun P hP => by
    have := (hm P).1 hP
    have := (abs_le.1 (h1 P)).2
    rw [aux_eq_lem_16470, aux_eq_lem_1001]
    omega] at e
  simpa using e

theorem finrank_alg_hom_lt_lem (h : AuxStruct49) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {g : L} {m : ℕ}
    {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W g Q) (hν : ν.AuxNs627) :
    ∃ z ∈ aux_sym_2147 W.toSubring g, ∃ S : Finset (ResidueField W), S.card = finrank K⟮g⟯ L ∧ ∀ s ∈ S,
      ∃ (U : ValuationSubring L) (a : W), AuxNs4698 W U ∧ U.valuation g < 1 ∧
        U.valuation (z - algebraMap K L a) < 1 ∧ residue W a = s := by
  classical
  have hg := ν.tr
  have hc := h.closure K L W hW g hg
  have hb := h.basic K L W hW
  have hfin := hc.1
  have h_step_21260 := hc.2.2.2.2.1
  have := hb.1
  have := hb.2.1
  have h_step_35645 := hb.2.2.1
  have h_step_51704 := hb.2.2.2.1
  have hfr := (h.frame K L W hW g hg).1
  have hon := (h.aux_sym_1139 K L W hW g m Q ν).1
  clear hc hb
  have hFn : ∀ V : AuxNs5 L W, aux_sym_6047 (ResidueField W) V.auxDef_206 := fun V => (h_step_35645 V).1
  have aux_sym_6778 : ∀ V ∈ aux_decl_481 W g, Transcendental (ResidueField W) (V.aux_sym_27 g) := fun V hV => ((h_step_35645 V).2.2.1 g).1 hV
  have hz := fun V hV => finrank_card_iff_lem (aux_sym_6778 V hV) fun P => hν.2 ⟨V, P⟩ hV
  obtain ⟨Z, aux_sym_5944, hZc⟩ : ∃ Z : Finset (AuxNs364 L W), (∀ b, b ∈ Z ↔ b.1 ∈ aux_decl_481 W g ∧ b.2.1 (b.1.aux_sym_27 g) < 1) ∧
      Z.card = finrank K⟮g⟯ L := by
    refine ⟨hfin.toFinset.sigma fun V => (aux_sym_3308 (ResidueField W) (V.aux_sym_27 g))⁺.support, fun b => ?_, ?_⟩
    · rw [Finset.mem_sigma, Set.Finite.mem_toFinset]
      exact and_congr_right fun hV => (hz _ hV).2 _
    · rw [Finset.card_sigma, ← hfr, finsum_mem_eq_finite_toFinset_sum _ hfin]
      exact Finset.sum_congr rfl fun V hV => (hz V (hfin.mem_toFinset.1 hV)).1
  have hN : ∀ b ∈ ν.N, b.2.1 (b.1.aux_sym_27 g) = 1 := by
    intro b h_step_20824
    obtain ⟨a, ha, ho⟩ := hν.1 b (.inl h_step_20824)
    have h_step_24638 : a ∈ W := (W.valuation_le_one_iff a).1 ha.le
    have hgV : g ∈ b.1.V := (ν.on b h_step_20824).1
    rw [b.1.aux_eq_lem_5028 hgV ((b.1.above a).2 h_step_24638), b.1.aux_sym_4371 ⟨a, h_step_24638⟩] at ho
    have aux_sym_6612 : residue W ⟨a, h_step_24638⟩ ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff]
      exact ha.not_lt
    have n0 : b.1.aux_sym_27 g - algebraMap _ _ (residue W ⟨a, h_step_24638⟩) ≠ 0 := fun e => by simp [e, aux_sym_360.aux_sym_61] at ho
    have hlt := (b.2.aux_lem_281 n0).1 (by omega)
    have h1 := b.2.2.2 _ aux_sym_6612
    exact (Valuation.map_eq_of_sub_lt _ (hlt.trans_eq h1.symm)).trans h1
  obtain ⟨e, he⟩ : ∃ e : AuxNs364 L W → ℕ, Set.InjOn e Z :=
    Set.countable_iff_exists_injOn.1 Z.finite_toSet.countable
  let c : AuxNs364 L W → ResidueField W := fun b => if b ∈ Z then (e b : ResidueField W) else 0
  have hy : ∀ V : AuxNs5 L W, ∃ y : V.auxDef_206, V ∈ aux_decl_481 W g → ∀ P : aux_sym_360 (ResidueField W) V.auxDef_206, P.1 (V.aux_sym_27 g) ≤ 1 →
      P.1 y ≤ 1 ∧ ((⟨V, P⟩ : AuxNs364 L W) ∈ Z ∪ ν.N → P.1 (y - algebraMap _ _ (c ⟨V, P⟩)) < 1) := by
    intro V
    by_cases hV : V ∈ aux_decl_481 W g
    · obtain ⟨y, hy⟩ := aux_decl_760 h (aux_sym_6778 V hV) ((Z ∪ ν.N).preimage (fun P => (⟨V, P⟩ : AuxNs364 L W))
        fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj e).2) fun P => c ⟨V, P⟩
      exact ⟨y, fun _ P hP => ⟨(hy P hP).1, fun hm => (hy P hP).2 (Finset.mem_preimage.2 hm)⟩⟩
    · exact ⟨0, fun hV' => absurd hV' hV⟩
  choose y hy using hy
  have h_step_18367 : ∀ b ∈ ν.N, b.2.ev (y b.1) = 0 := by
    intro b h_step_20824
    have h1 := (hy b.1 (ν.on b h_step_20824) b.2 (hN b h_step_20824).le).2 (Finset.mem_union_right _ h_step_20824)
    have h2 : c b = 0 := ite_eq_right fun hm => ((aux_sym_5944 b).1 hm).2.ne (hN b h_step_20824)
    exact (b.2.aux_sym_4299 h1).trans h2
  obtain ⟨z, aux_sym_1439, hzy⟩ := hon y (fun b hV hgb => (hy b.1 hV b.2 (((h_step_51704 b).2 g).2.1.1 hgb).2).1)
    fun b h_step_20824 b' h_step_1445 _ _ => by rw [h_step_18367 b h_step_20824, h_step_18367 b' h_step_1445]
  refine ⟨z, aux_sym_1439, Z.image c, ?_, fun s hs => ?_⟩
  · rw [← hZc]
    refine Finset.card_image_of_injOn fun b hb b' hb' hcc => he hb hb' ?_
    simp only [c, ite_eq_left (Finset.mem_coe.1 hb), ite_eq_left (Finset.mem_coe.1 hb')] at hcc
    exact_mod_cast hcc
  · obtain ⟨b, h_step_42077, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨hV, hlt⟩ := (aux_sym_5944 b).1 h_step_42077
    obtain ⟨a, ha⟩ := residue_surjective (R := W) (c b)
    have hzV : z ∈ b.1.V := ((h_step_21260 z).1 aux_sym_1439).2 _ hV
    have h_step_34449 : algebraMap K L a ∈ b.1.V := (b.1.above a).2 a.2
    refine ⟨b.ring, a, (h_step_51704 b).1, ((h_step_51704 b).2 g).2.2.2 ⟨hV.1, hlt⟩,
      ((h_step_51704 b).2 _).2.2.2 ⟨sub_mem hzV h_step_34449, ?_⟩, ha⟩
    rw [b.1.aux_eq_lem_5028 hzV h_step_34449, b.1.aux_sym_4371, ha, hzy _ hV]
    exact (hy b.1 hV b.2 hlt.le).2 (Finset.mem_union_left _ h_step_42077)

theorem aux_lem_32280 (h : AuxStruct49) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) (hg : Transcendental K f⁻¹) {z : L} (hz : z ∈ aux_sym_2147 W.toSubring f⁻¹) :
    ∃ n : ℕ, f ^ n * z ∈ aux_sym_2147 W.toSubring f := by
  have hc := h.closure K L W hW f hf
  have hc' := h.closure K L W hW f⁻¹ hg
  have hc3 := hc.2.2.1
  have h_step_8279 := hc.2.2.2.1
  have h_step_21260 := hc.2.2.2.2.1
  obtain ⟨aux_sym_10234, hz2⟩ := (hc'.2.2.2.2.1 z).1 hz
  replace aux_sym_10234 := (hc'.2.2.2.1 z).1 aux_sym_10234
  clear hc hc'
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, by simp⟩
  have aux_sym_1305 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨S, hS⟩ : ∃ S : Finset (aux_sym_360 K L), ∀ P : aux_sym_360 K L, P.1 f ≠ 1 → P ∈ S :=
    ⟨(aux_lem_573 aux_sym_1305).toFinset, fun P hP =>
      (Set.Finite.mem_toFinset _).2 (show P ∈ {P : aux_sym_360 K L | P.1 f ≠ 1} from hP)⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.sup fun P => (-P.aux_sym_61 z).toNat := ⟨_, rfl⟩
  refine ⟨n, (h_step_21260 _).2 ⟨(h_step_8279 _).2 fun P hP => ?_, fun V hV =>
    mul_mem (pow_mem hV.1 _) (hz2 V (hc3 ▸ hV))⟩⟩
  by_cases hP1 : P.1 f = 1
  · rw [map_mul, map_pow, hP1, one_pow, one_mul]
    exact aux_sym_10234 P (by rw [map_inv₀, hP1, inv_one])
  · have h1 : 0 < P.aux_sym_61 f := (P.aux_lem_281 aux_sym_1305).2 (lt_of_le_of_ne hP hP1)
    have h2 : (-P.aux_sym_61 z).toNat ≤ n := hn ▸ Finset.le_sup (f := fun P => (-P.aux_sym_61 z).toNat) (hS P hP1)
    rw [← P.aux_lem_29087, P.aux_lem_136 (pow_ne_zero _ aux_sym_1305) z0, ← zpow_natCast, P.aux_eq_lem_11419]
    have h3 : ((-P.aux_sym_61 z).toNat : ℤ) ≤ n := by exact_mod_cast h2
    have h4 : -P.aux_sym_61 z ≤ ((-P.aux_sym_61 z).toNat : ℤ) := Int.self_le_toNat _
    nlinarith

end aux_sym_5167.AuxNs99.AuxNs6452
