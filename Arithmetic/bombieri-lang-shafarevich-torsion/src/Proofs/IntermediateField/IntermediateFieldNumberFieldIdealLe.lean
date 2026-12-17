import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly11
import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe4
import Proofs.Galois.GaloisPolyAlgHomEq

namespace AuxNs4304

open SchemeGaloisNs NumberField IntermediateField AuxNs1944.AuxNs5077

variable {L : AuxStruct297} [NumberField L] {p n : ℕ}

private theorem number_field_norm_le_of_ring_hom_lem [Fact p.Prime] (h : ¬ (p : ℤ) ∣ discr L) (ι : aux_sym_4014 →+* PadicAlgCl p) {γ : RingAut aux_sym_4014}
    {z : aux_sym_4014} (hz : z ∈ L) (ne : γ z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖ := by
  obtain ⟨y, hy⟩ := norm_le_of_ring_hom_lem (aux_lem_33054 h) (ι.comp ((γ : aux_sym_4014 →+* aux_sym_4014).comp (algebraMap L aux_sym_4014)))
    (ι.comp (algebraMap L aux_sym_4014)) fun e => ne (ι.injective (RingHom.congr_fun e ⟨z, hz⟩))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖)
    (have := (RingOfIntegers.basis L).index_nonempty; Finset.univ_nonempty)
  let j := algebraMap (𝓞 L) aux_sym_4014
  exact ⟨i, (hy.trans_eq (one_mul _)).trans (norm_le_of_number_field_lem_5 ((ι.comp ((γ : aux_sym_4014 →+* aux_sym_4014).comp j)).toAddMonoidHom -
    (ι.comp j).toAddMonoidHom) (norm_nonneg _) (fun k => (congrArg norm (map_sub ι _ _)).ge.trans
      (hi k (Finset.mem_univ k))) y)⟩

theorem aux_lem_26626 : numberFieldPrimeDef := fun L _ n => by
  refine ⟨fun h p hp hn c => ?_, fun h z hz p hp ι γ hn f => by_contra fun ne => ?_⟩
  · have := Fact.mk hp
    have : NumberField (⊥ : AuxStruct297) := {}
    refine AuxNs5712.of_prime_lem_75 (K := ⊥) (fun c => ?_) (fun w hw γ ⟨E, f⟩ z hz => h z hz E.p E.e γ.1
      (hn.trans_eq ((Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 (Int.natCast_dvd_natCast.1
        ((AuxNs372.AuxNs79.aux_iff_lem_249 ⟨E.p, E.e, E.above⟩ _).1 hw))).symm) f) (Int.natCast_dvd.1 c)
    rw [discr_eq_discr_of_algEquiv _ (botEquiv ℚ aux_sym_4014), discr_rat] at c
    exact hp.not_dvd_one c
  obtain ⟨i, hi⟩ := number_field_norm_le_of_ring_hom_lem (h p hp.out hn) ι hz ne
  exact hi.not_gt (by simpa using f _ (aux_sym_3266 (ι.comp (algebraMap L aux_sym_4014)) _))

private theorem aux_lem_159 [hp : Fact p.Prime] (h : (p : ℤ) ∣ discr L) : ∃ (x y : 𝓞 L) (k : ℕ)
    (ι : L →+* PadicAlgCl p), y * p = x ^ (k + 1) ∧ ‖(p : PadicAlgCl p)‖ < ‖ι x‖ := by
  by_contra! c
  have hu : AuxNs1944.AuxNs2701 L p := fun ι z hz => by
    have le : (Ideal.span {(p : 𝓞 L)}).radical ≤ (aux_decl_50 ι).asIdeal := (aux_decl_50 ι).isPrime.isRadical.radical_le_iff.2
      ((Ideal.span_singleton_le_iff_mem _).2 ((aux_iff_lem_1077 ι).2 dvd_rfl))
    obtain ⟨x, ⟨k, hk⟩, hx⟩ := SetLike.not_le_iff_exists.1 fun s : (Ideal.span {(p : 𝓞 L)}).radical ≤
        (aux_decl_50 ι).asIdeal ^ 2 => by
      obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 s
      have I₀ : I ≠ 0 := by
        rintro rfl
        simpa [hp.out.ne_zero] using Ideal.le_radical.trans hI.le
      have : (aux_decl_50 ι).asIdeal * I ≤ (aux_decl_50 ι).asIdeal ^ 2 * I := hI ▸ fun a ha => Ideal.mem_radical_of_pow_mem
        (hI ▸ Ideal.mul_mono_right (Ideal.pow_le_self two_ne_zero) (mul_pow _ I 2 ▸ Ideal.pow_mem_pow ha 2))
      rw [← Ideal.dvd_iff_le, mul_dvd_mul_iff_right I₀, sq] at this
      exact (aux_decl_50 ι).irreducible.not_isUnit ((aux_decl_50 ι).irreducible.squarefree _ this)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.pow_mem_of_pow_mem _ hk k.le_succ)
    have aux_sym_4795 := aux_eq_lem_4290 (le ⟨k, hk⟩) hx
    have lt : ‖ι x‖ < 1 := le ⟨k, hk⟩
    have pos : 0 < ‖ι x‖ := norm_pos_iff.2 fun e => hx (by
      rw [map_eq_zero, RingOfIntegers.coe_eq_zero_iff] at e
      exact e ▸ zero_mem _)
    have e := norm_log_eq_of_exp_lem ι aux_sym_4795 (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : L) ≠ 0)
    rw [map_natCast] at e
    have up : ‖(p : PadicAlgCl p)‖ ≤ ‖ι x‖ := e.trans_le ((zpow_le_zpow_right_of_le_one₀ pos lt.le
      ((zpow_lt_one_iff_right_of_lt_one₀ pos lt).1 (e ▸ norm_iff_lem_26.2 dvd_rfl))).trans_eq (zpow_one _))
    exact ⟨_, by rw [norm_log_eq_of_exp_lem ι aux_sym_4795 hz, le_antisymm (c x y k ι hy) up, norm_eq_lem_11, inv_zpow']⟩
  have h2 := finrank_norm_le_of_ring_hom_lem_4 le_rfl (norm_le_of_ring_hom_lem hu)
  rw [one_pow, one_mul, ← norm_natAbs] at h2
  exact absurd (norm_iff_lem_26.2 (Int.natCast_dvd.1 h)) (not_lt.2 h2)

private theorem prime_iff_of_number_field_lem {z : aux_sym_4014} [NumberField ℚ⟮z⟯] :
    ringHomPrimeDef_8 n z ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr ℚ⟮z⟯ :=
  Iff.trans ⟨fun h x hx p hp ι γ hn f => aux_sym_9224.aux_sym_7783.aux_iff_lem_1544.2 (@h p hp ι γ hn f) x hx,
    fun h => h z (mem_adjoin_simple_self ℚ z)⟩ (aux_lem_26626 _ n)

private theorem number_field_lem (z : aux_sym_4014) : NumberField ℚ⟮z⟯ :=
  have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z).isIntegral
  {}

private theorem list_iff_lem_2 {z : aux_sym_4014} : ringHomPrimeDef_8 n z ↔ ∃ l : List aux_sym_4014,
    (∀ x ∈ l, AuxNs4074 n x {w | w ∈ [1]}) ∧
      ∀ γ : RingAut aux_sym_4014, γ z = z ∨ AuxNs4074 n 1 {w | w ∈ l.map fun x => γ x - x} := by
  have := number_field_lem z
  refine ⟨fun h => ⟨Finset.univ.toList.map fun i => (RingOfIntegers.basis ℚ⟮z⟯ i : ℚ⟮z⟯), fun x hx p _ ι _ => ?_,
    fun γ => or_iff_not_imp_left.2 fun ne p hp ι hn => ?_⟩, fun ⟨l, int, h⟩ p _ ι γ hn f =>
      (h γ).resolve_right fun d => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨1, by simp, one_ne_zero, by simpa using aux_sym_3266 (ι.comp (algebraMap ℚ⟮z⟯ aux_sym_4014)) _⟩
  · obtain ⟨i, hi⟩ := number_field_norm_le_of_ring_hom_lem (prime_iff_of_number_field_lem.1 h p hp.out hn) ι (mem_adjoin_simple_self ℚ z) ne
    exact ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))),
      fun e => hi.not_gt (by simp [e]), by rwa [map_one, norm_one]⟩
  obtain ⟨_, m, -, le⟩ := d p ι hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
  exact le.not_gt (by simpa using f x (by simpa using int x hx p ι hn))

private theorem prime_iff_lem_3 {z : aux_sym_4014} : ¬ ringHomPrimeDef_8 n z ↔ ∃ w : aux_sym_4014 × ℕ × ℕ, w.2.1.Prime ∧
    w.1 ∈ ℚ⟮z⟯ ∧ AuxNs4074 n (w.1 ^ (w.2.2 + 1)) {v | v ∈ [(w.2.1 : aux_sym_4014)]} ∧
      ¬ AuxNs4074 n w.1 {v | v ∈ [(w.2.1 : aux_sym_4014)]} := by
  have := number_field_lem z
  rw [prime_iff_of_number_field_lem]
  refine ⟨fun h => ?_, fun ⟨⟨x, p, k⟩, hp, hx, d, d'⟩ h => d' fun q hq ι hn =>
    ⟨p, by simp, Nat.cast_ne_zero.2 hp.ne_zero, ?_⟩⟩
  · push Not at h
    obtain ⟨p, hp, hn, h⟩ := h
    have := Fact.mk hp
    obtain ⟨x, y, k, ι, e, lt⟩ := aux_lem_159 h
    refine ⟨⟨(x : ℚ⟮z⟯), p, k⟩, hp, Subtype.prop _, fun q _ τ _ =>
      ⟨p, by simp, Nat.cast_ne_zero.2 hp.ne_zero, ?_⟩, fun d => ?_⟩
    · have := congrArg (algebraMap _ aux_sym_4014) e
      rw [map_mul, map_pow, map_natCast] at this
      refine (congrArg (‖τ ·‖) this).ge.trans ?_
      rw [map_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (aux_sym_3266 (τ.comp (algebraMap ℚ⟮z⟯ aux_sym_4014)) y)
    let _ := ι.toAlgebra
    have : Algebra.IsAlgebraic ℚ⟮z⟯ aux_sym_4014 := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let τ : aux_sym_4014 →ₐ[ℚ⟮z⟯] PadicAlgCl p := IsAlgClosed.lift
    obtain ⟨_, m, -, le⟩ := d p τ.toRingHom hn
    rw [List.mem_singleton.1 m, map_natCast] at le
    exact lt.not_ge ((congrArg norm (τ.commutes _)).ge.trans le)
  obtain ⟨_, m, -, le⟩ := d q ι hn
  rw [List.mem_singleton.1 m, map_pow, norm_pow, map_natCast] at le
  rw [map_natCast]
  by_cases c : q ∣ p
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq.out hp).1 c
    rcases eq_or_ne x 0 with rfl | x₀
    · simp
    obtain ⟨a, ha⟩ := aux_lem_33054 (h q hp hn) (ι.comp (algebraMap ℚ⟮z⟯ aux_sym_4014)) ⟨x, hx⟩ (mt Subtype.ext_iff.1 x₀)
    have lt := (pow_lt_one_iff_of_nonneg (norm_nonneg _) k.succ_ne_zero).1 (le.trans_lt (norm_iff_lem_26.2 c))
    rw [show ‖ι x‖ = _ from ha] at lt ⊢
    rw [norm_eq_lem_11, ← zpow_neg_one]
    exact zpow_le_zpow_right₀ aux_lt_lem_633.le (Int.le_sub_one_of_lt ((zpow_lt_one_iff_right₀ aux_lt_lem_633).1 lt))
  exact ((pow_le_one_iff_of_nonneg (norm_nonneg _) k.succ_ne_zero).1
    (le.trans (IsUltrametricDist.norm_natCast_le_one _ _))).trans (not_lt.1 (mt norm_iff_lem_26.1 c))

open aux_sym_9224.aux_sym_7783

attribute [local irreducible] Computable ComputablePred REPred AuxNs4074 ringHomPrimeDef_8 aux_sym_5799

variable [Primcodable aux_sym_4014]
  (aux_sym_1192 : ComputablePred fun x : ℕ × aux_sym_4014 × List aux_sym_4014 => AuxNs4074 x.1 x.2.1 {z | z ∈ x.2.2})
include aux_sym_1192

private theorem mem_of_computable_list_lem_4 {α : Type} [Primcodable α] {f : α → ℕ} {u : α → aux_sym_4014} {l : α → List aux_sym_4014}
    (hf : Computable f) (hu : Computable u) (hl : Computable l) :
    ComputablePred fun a => AuxNs4074 (f a) (u a) {z | z ∈ l a} :=
  (aux_lem_18339 aux_sym_1192 (hf.pair (hu.pair hl))).of_eq fun _ => Iff.rfl

section
variable [ComputableClass]

private theorem list_eq_of_computable_lem {I : List aux_sym_4014 × List aux_sym_4014 → List (List aux_sym_4014)} (hI : Computable I) :
    ComputablePred fun a : (ℕ × aux_sym_4014) × List aux_sym_4014 => (∀ x ∈ a.2, AuxNs4074 a.1.1 x {w | w ∈ [1]}) ∧
    ∀ t ∈ I ([], a.1.2 :: a.2), aux_sym_5799 (a.1.2 :: a.2) t a.1.2 = a.1.2 ∨
      AuxNs4074 a.1.1 1 {w | w ∈ a.2.map fun x => aux_sym_5799 (a.1.2 :: a.2) t x - x} := by
  refine aux_lem_30575 ?_ ?_
  · refine mem_of_computable_list_lem ?_ (by fun_prop)
    exact mem_of_computable_list_lem_4 aux_sym_1192 (by fun_prop) .snd (.const _)
  refine mem_of_computable_list_lem ?_ (by fun_prop)
  exact aux_lem_21777 (aux_eq_lem_7371 (by fun_prop) (by fun_prop)) (mem_of_computable_list_lem_4 aux_sym_1192 (by fun_prop) (.const _) (by fun_prop))

private theorem prime_mem_lem : ComputablePred fun b : (ℕ × aux_sym_4014) × aux_sym_4014 × ℕ × ℕ => b.2.2.1.Prime ∧ b.2.1 ∈ ℚ⟮b.1.2⟯ ∧
    AuxNs4074 b.1.1 (b.2.1 ^ (b.2.2.2 + 1)) {v | v ∈ [(b.2.2.1 : aux_sym_4014)]} ∧
      ¬ AuxNs4074 b.1.1 b.2.1 {v | v ∈ [(b.2.2.1 : aux_sym_4014)]} := by
  have h₁ : Computable fun b : (ℕ × aux_sym_4014) × aux_sym_4014 × ℕ × ℕ => b.1.1 := by fun_prop
  have h₂ : Computable fun b : (ℕ × aux_sym_4014) × aux_sym_4014 × ℕ × ℕ => b.2.1 := by fun_prop
  have h₃ : Computable fun b : (ℕ × aux_sym_4014) × aux_sym_4014 × ℕ × ℕ => b.2.2.1 := by fun_prop
  have h₄ : Computable fun b : (ℕ × aux_sym_4014) × aux_sym_4014 × ℕ × ℕ => [(b.2.2.1 : aux_sym_4014)] := by fun_prop
  have h₅ : Computable fun b : (ℕ × aux_sym_4014) × aux_sym_4014 × ℕ × ℕ => b.2.2.2 + 1 := by fun_prop
  have h₆ := aux_lem_18339 (aux_sym_9224.AuxNs810.aux_mem_lem_2240 aux_sym_9224.aux_lem_26308) ((Computable.snd.comp (Computable.fst)).pair h₂)
  exact aux_lem_30575 (prime_of_computable_lem h₃) (aux_lem_30575 h₆ (aux_lem_30575 
    (mem_of_computable_list_lem_4 aux_sym_1192 h₁ (aux_lem_15354 h₂ h₅) h₄) 
    (mem_of_computable_list_lem_4 aux_sym_1192 h₁ h₂ h₄).not))

end

theorem aux_lem_28529 (field : computableDef_38) :
    ComputablePred fun x : ℕ × aux_sym_4014 => ringHomPrimeDef_8 x.1 x.2 := by
  have : ComputableClass := ⟨field.1, field.2⟩
  obtain ⟨I, hI, image⟩ := aux_sym_9224.AuxNs810.computable_list_iff_lem_2 aux_sym_9224.aux_lem_26308
  have yes := aux_sym_9224.AuxNs3469.aux_exists_lem_440 (list_eq_of_computable_lem aux_sym_1192 hI)
  have no := aux_sym_9224.AuxNs3469.aux_exists_lem_440 (prime_mem_lem aux_sym_1192)
  simp only [← prime_iff_lem_3] at no
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨yes.of_eq fun a => ?_, no⟩
  rw [list_iff_lem_2]
  dsimp only
  refine exists_congr fun l => and_congr_right' ?_
  have key (γ : RingAut aux_sym_4014) : aux_sym_5799 (a.2 :: l) ((a.2 :: l).map γ) a.2 = γ a.2 ∧
      (l.map fun x => aux_sym_5799 (a.2 :: l) ((a.2 :: l).map γ) x - x) = l.map fun x => γ x - x :=
    ⟨eq_of_list_lem_37 γ List.mem_cons_self, List.map_congr_left fun x hx => by rw [eq_of_list_lem_37 γ (List.mem_cons_of_mem _ hx)]⟩
  refine ⟨fun h γ => ?_, fun h t ht => ?_⟩
  · rw [← (key γ).1, ← (key γ).2]
    exact h _ ((image _ _ _).2 ⟨γ, nofun, rfl⟩)
  obtain ⟨γ, -, rfl⟩ := (image _ _ _).1 ht
  rw [(key γ).1, (key γ).2]
  exact h γ

end AuxNs4304
