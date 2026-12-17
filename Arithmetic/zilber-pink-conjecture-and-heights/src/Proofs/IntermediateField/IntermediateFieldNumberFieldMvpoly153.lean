import Proofs.MvPolynomial.MvpolyMatrixAlgHom15
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq54
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2880
open Matrix Complex aux_sym_9078 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
open Height
variable {g r M : ℕ}

theorem of_number_field_ring_hom_lem_6 {k G : Type} [Field k] [NumberField k] [Field G] (K : Subfield G) (φ : k →+* G) (a : k) :
    IsAlgebraic K (φ a) := by
  haveI : CharZero G := (RingHom.charZero_iff φ.injective).1 inferInstance
  exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom φ.toRatAlgHom).tower_top K

theorem tendsto_nhds_iff_lem_6 {S : AuxNs2700} {z : aux_sym_5734 S} :
    aux_sym_8122 S z ∈ S.o ↔ Tendsto (fun m => @aux_sym_9766 _ (S.aux_sym_1319 m) (z m) / S.h m) S.𝒰 (𝓝 0) := tendsto_nhds_iff_lem_3
theorem aux_mem_lem_1613 {S : AuxNs2700} {z : aux_sym_5734 S} {C : ℝ} (h : ∀ m, @aux_sym_9766 _ (S.aux_sym_1319 m) (z m) ≤ C * S.h m) : aux_sym_8122 S z ∈ S.AuxStruct4 :=
  ⟨z, C, rfl, .of_forall fun m => (div_le_iff₀ (S.pos m)).2 (h m)⟩

theorem aux_sym_4348 (good : auxDef_1748) (aux_sym_9404 : aux_sym_7922) (par : AuxNs3165) (aux_sym_4076 : auxDef_7909) : auxDef_4527 := by
  classical
  intro h0 sz u1 h_step_41160 flow aux_sym_3864 aux_sym_2320 tan aux_sym_7633 aux_sym_3533 _ g
  refine AuxNs1460.mono (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (sz g) (tan g)) (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (aux_sym_7633 g) (good g))
    (show AuxNs1460 fun M => 4 ∣ M from ⟨4, by norm_num, fun _ _ h => h⟩))) ?_
  rintro M hM ⟨⟨⟨aux_sym_8737, sz⟩, tan⟩, ⟨aux_sym_7633, c, 𝒯, hg⟩, h4⟩ r 𝔲 D E _ V hV
  suffices H : ∀ θ, ∃ C : ℝ, ∀ p : aux_sym_6279 D E V θ, ht p.y ≤ C * (finrankLogDef_3 p.k + p.t + Module.finrank ℚ p.k) by
    choose C hC using H
    refine ⟨∑ θ, |C θ|, fun T hT k k₁ _ _ y t a1 a2 a3 aux_sym_6438 ⟨s, c, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ aux_sym_6135 aux_sym_1912 => ?_⟩
    choose c' hc' using ((aux_sym_9404 g r M _ 𝒯 hg).off T aux_sym_6438.1).2
    obtain ⟨p1, p2, aux_sym_838⟩ := aux_lem_24013 k aux_sym_1912
    refine (hC (s, fun o => if aux_sym_2832.co M T (o, c o) = 0 then c' o else c o, {j | aux_sym_2832.co M T j = 0})
      ⟨T, k, k₁, inferInstance, inferInstance, y, t, hT, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, aux_sym_8407, fun o => ?_, fun μ hμ => ?_,
        fun _ => Iff.rfl⟩).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun θ _ => abs_nonneg (C θ)) (Finset.mem_univ _))) (by positivity))
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg aux_sym_6691, if_neg ((aux_sym_5404 μ hμ).trans_ne aux_sym_6691), aux_sym_5404 μ hμ]
  clear hg
  rintro ⟨s, c₀, Z⟩
  by_contra hn
  choose p hp using fun m : ℕ => not_forall.1 (not_exists.1 hn ((m : ℝ) + 1))
  clear hn
  have aux_sym_4257 := fun m => aux_lem_24013 _ (p m).wt
  have q0 : ∀ m, 0 < finrankLogDef_3 (p m).k + (p m).t + Module.finrank ℚ (p m).k := fun m => by
    linarith [(aux_sym_4257 m).1, (aux_sym_4257 m).2.1, (aux_sym_4257 m).2.2]
  have aux_sym_7125 := fun a C a0 ha => aux_sym_6638 (a := a) (C := C) a0 ha q0 fun m => not_le.1 (hp m)
  let S : AuxNs2700 := ⟨hyperfilter ℕ, fun m => (p m).k, fun m => (p m).aux_sym_1319, fun m => ht (p m).y,
    fun m => (mul_pos (by positivity) (q0 m)).trans (not_le.1 (hp m)),
    aux_sym_7125 _ 1 (fun m => add_nonneg (aux_sym_4257 m).1 (aux_sym_4257 m).2.2.le) fun m => by linarith [(aux_sym_4257 m).2.1]⟩
  obtain ⟨k₀, k₁, u1, aux_sym_8753, aux_sym_10939, u4⟩ := u1 S
  obtain ⟨e₁, he₁⟩ := aux_sym_4076 r 𝔲 s (p 0).bij
  obtain ⟨e₂, 𝒢, he₂, h𝒢⟩ := par g r M 𝔲 D E V c₀ hV
  have pp : ∀ χ, aux_sym_8204 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun μ => (he₁ μ).1, he₂⟩
  have hT : ∀ m, (p m).T ∈ aux_sym_10858 g r := fun m => (p m).aux_sym_8060.1
  have aux_sym_10199 := fun m c => mem_of_sum_prod_lem (fun e => (aux_sym_7633 r 𝔲 D).1 _ (hT m) _ e (p m).ζ (p m).rat) c pp
  have cn := fun m => aux_eq_lem_8891 (M := M) (hT m).1
  obtain ⟨z, hz⟩ : ∃ z : aux_sym_3063 g r M ⊕ (aux_sym_9930 r ⊕ Fin D.n) → ∀ m, (p m).k,
      ∀ j m, (z j m : ℂ) = aux_sym_10007 c₀ (Sum.elim e₁ e₂) (p m).T j := ⟨fun j m => ⟨_, aux_sym_10199 m c₀ j⟩, fun _ _ => rfl⟩
  have aux_sym_6799 : ∀ o c m, (z (.inl (o, c)) m : ℂ) = aux_sym_2832.co M (p m).T (o, c) / aux_sym_2832.co M (p m).T (o, c₀ o) := fun o c m => by
    rw [hz, aux_sym_10007, Sum.elim_inl]
  have aux_sym_9717 : ∀ c m, (z (.inl (none, c)) m : ℂ) = aux_sym_177 M (c₀ none) (aux_sym_358 (p m).T) c := fun c m => by
    rw [aux_sym_6799, cn, cn, aux_sym_177]
  have aux_sym_6786 : ∀ c, aux_sym_8122 S (z (.inl (none, c))) ∈ k₀ := fun c => by
    refine u1.ge (tendsto_nhds_iff_lem_6.2 (aux_sym_7125 (fun m => aux_sym_9766 (z (.inl (none, c)) m)) |aux_sym_8737| (fun m => aux_le_lem_3373 _) fun m => ?_))
    obtain ⟨y, hy⟩ : ∃ y : aux_sym_6119 g M × aux_sym_6119 g M → (p m).k,
        ∀ c, (y c : ℂ) = aux_sym_9136 M (aux_sym_358 (p m).T) c.1 / aux_sym_9136 M (aux_sym_358 (p m).T) c.2 :=
      ⟨fun c => ⟨aux_sym_9136 M (aux_sym_358 (p m).T) c.1 / aux_sym_9136 M (aux_sym_358 (p m).T) c.2, by
        have := aux_sym_10199 m (fun _ => c.2) (.inl (none, c.1))
        rwa [aux_sym_10007, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show z (.inl (none, c)) m = y (c, c₀ none) from Subtype.ext (by rw [aux_sym_9717, hy, aux_sym_177])]
    exact (aux_le_lem_1191 y _).trans ((sz _ (hT m).2 _ y (p m).ζ hy).trans (mul_le_mul (le_abs_self _)
      (by linarith [(aux_sym_4257 m).2.1]) (add_nonneg (aux_sym_4257 m).1 (aux_sym_4257 m).2.2.le) (abs_nonneg _)))
  have aux_sym_2745 : ∀ a (h : ∀ m, a ∈ (p m).k), aux_sym_8122 S (fun m => ⟨a, h m⟩) ∈ k₀ := fun a h => u4 _
    (of_number_field_ring_hom_lem_6 k₀ (((aux_sym_157 S.𝒰).comp (Pi.constRingHom ℕ ℂ)).comp (algebraMap (p 0).k ℂ)) ⟨a, h 0⟩)
  have aux_sym_5630 : ∀ m o, aux_sym_3795 M (aux_sym_358 (p m).T) (c₀ o) (aux_sym_2814 (p m).T o) ≠ 0 := fun m o =>
    left_ne_zero_of_mul (aux_sym_2649 (M := M) (hT m).1 o _ ▸ (p m).ne o)
  obtain ⟨n, hn⟩ := aux_sym_2320 g M h4 hM
  choose v v1 v2 using fun m => triv (p m).k
  choose A _ hA using fun m o => hn (aux_sym_358 (p m).T) (hT m).2 (p m).k (c₀ none) (c₀ o) (aux_sym_2814 (p m).T o)
    (fun c => z (.inl (none, c)) m) (fun c => z (.inl (o, c)) m) (v m) 0 (p m).ζ (cn m _ ▸ (p m).ne none) (aux_sym_5630 m o)
    (fun c => ⟨aux_sym_9717 c m, by rw [aux_sym_6799, aux_sym_2649 (hT m).1, aux_sym_2649 (hT m).1, mul_div_mul_right _ _ (AuxNs6879.aux_ne_zero_lem_866 _)], v1 m _⟩)
    le_rfl (v2 m)
  choose 𝒟 W aux_sym_5952 using aux_sym_3864 g M h4 hM {c | (none, c) ∈ Z} (c₀ none)
  let AuxStruct54 : AuxStruct249 S (aux_sym_6554 r) (aux_sym_6119 g M) (aux_sym_9930 r ⊕ Fin D.n) := ⟨k₀, fun o c => z (.inl (o, c)), fun χ => z (.inr χ), Sum.elim e₁ e₂,
    c₀, fun m => ⟨_, (p m).ζ⟩, fun c => z (.inl (none, c)), fun o b c m => A m o b c, W, fun m => AuxNs104 M 𝔲 (p m).T,
    fun m => (p m).t, fun m => complexDef_256 (c₀ none) (p m).T (p m).k⟩
  have L : aux_sym_6097 AuxStruct54 (fun m => (p m).T) 𝒟 := ⟨hT, fun m => (p m).ne, fun o c => hz (.inl (o, c)), fun χ => hz (.inr χ),
    fun χ => (pp χ).1,
    fun _ => rfl, aux_sym_9717, hA, fun m c₁ => aux_sym_5952 c₁ _ (hT m).2 (Set.ext fun c => (cn m c ▸ (p m).aux_sym_1389 (none, c) :))
      fun h => (p m).ne none (((p m).aux_sym_1389 _).2 h), aux_sym_2745 _ fun m => (p m).ζ, aux_sym_6786⟩
  have hg := fun m => card_sum_ne_zero_of_number_field_lem (c₀ := c₀) h0 (p m).aux_sym_8060.2.2 (p m).ne (fun χ => (pp χ).1) (z · m) (hz · m)
  have ge : ∀ j, AuxStruct54.gen j = aux_sym_8122 S (z j) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩
  haveI : Nonempty (aux_sym_6119 g M) := ⟨c₀ none⟩
  refine L.fin (L.aux_decl_7 tan aux_sym_2320 h4 hM u1 u4 (fun a ha => aux_sym_8753.le ((IntermediateField.adjoin_le_iff
    (T := k₁.toIntermediateField fun x => aux_sym_10939 x.2)).2 ?_ ha)) ?_
    ⟨fun m => (p m).wt, aux_sym_7125 _ 1 (fun m => (aux_sym_4257 m).2.1) fun m => by linarith [(aux_sym_4257 m).1, (aux_sym_4257 m).2.2]⟩
    (fun j m m' h h' => h (((p m).aux_sym_1389 j).2 (((p m').aux_sym_1389 j).1 h'))) (fun _ => rfl) (fun _ => rfl) pp) h0 h_step_41160 aux_sym_3533 flow tan
    E.toSubfield (fun a ha => aux_sym_2745 a fun m => (p m).le ha) fun m Δ Y a1 a2 a3 aux_sym_6438 =>
      (h𝒢 _ (p m).mem (p m).ne).2 Δ Y a1 a2 a3 (p m).aux_sym_8474 (fun f hf => ?_) _ _ pp
  · rintro _ ⟨j, rfl⟩
    rw [ge]
    exact aux_sym_8753.ge (aux_mem_lem_1613 fun m => (hg m).1 j)
  · by_contra hc
    have t1 : ∀ j, Tendsto (fun m => aux_sym_9766 (z j m) / ht (p m).y) (hyperfilter ℕ) (𝓝 0) := fun j => by
      have a1 : AuxStruct54.gen j ∈ k₀ := not_not.1 (not_exists.1 hc j)
      rw [ge] at a1
      have a2 := (tendsto_nhds_iff_lem_6 (S := S) (z := z j)).1 (u1.le a1)
      exact a2
    have t0 := ((tendsto_finset_sum Finset.univ fun j _ => t1 j).const_mul 4).const_mul
      (Fintype.card (aux_sym_3063 g r M × aux_sym_3063 g r M) : ℝ)
    rw [Finset.sum_const_zero, mul_zero, mul_zero] at t0
    refine absurd (ge_of_tendsto' t0 fun m => ?_) (not_le.2 zero_lt_one)
    refine ((one_le_div (show 0 < ht (p m).y from S.pos m)).2 ((hg m).2 ?_)).trans (le_of_eq ?_)
    · rintro (_ | μ)
      · exact .inl rfl
      by_cases hμ : μ ∈ s
      · exact .inl ((p m).nm μ hμ)
      refine .inr ⟨.inl μ, (he₁ μ).2.1 hμ, ?_⟩
      rintro (_ | μ') h
      · exact .inr rfl
      by_cases hμ' : μ' ∈ s
      · exact .inr ((p m).nm μ' hμ')
      · exact .inl ((he₁ μ).2.2 μ' hμ' fun e => h (congrArg some e))
    · rw [mul_div_assoc, mul_div_assoc, aux_sym_8026 (z · m), Finset.sum_div]
  · have e : ∀ T : aux_sym_3628 (g + r), aux_sym_10007 c₀ (Sum.elim e₁ e₂) T ∘ Sum.map id .inr = aux_sym_10007 c₀ e₂ T := fun T =>
      funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)
    refine (aux_sym_6438 (MvPolynomial.rename (Sum.map id .inr) f) fun m => ?_).mono fun s h => ?_
    · exact (MvPolynomial.aeval_rename _ _ _).trans ((congrArg (aeval · f) (e _)).trans
        ((h𝒢 _ (p m).mem (p m).ne).1 f hf))
    · exact (congrArg (aeval · f) (e _)).symm.trans ((MvPolynomial.aeval_rename _ _ _).symm.trans h)

end aux_sym_2832.aux_sym_7288.aux_sym_2880
