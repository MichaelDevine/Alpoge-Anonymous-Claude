import Proofs.Derivation.DerivationMatrixDet49
import Proofs.IntermediateField.IntermediateFieldValuationPolyMem8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs64.AuxNs190
open aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs462.T

theorem aux_sym_79 {G B : Type} [Group G] [Fintype G] [CommRing B] [MulSemiringAction G B] (Q : Ideal B) [hQ : Q.IsPrime]
    (n : (Nat.card G : B) ∉ Q) (t : B) (h : ∀ g : G, (∀ b, g • b ∈ Q ↔ b ∈ Q) → g • t - t ∈ Q) :
    ∃ a c : B, (∀ g : G, g • a = a) ∧ (∀ g : G, g • c = c) ∧ c ∉ Q ∧ c * t - a ∈ Q := by
  classical
  let D : Subgroup G :=
    { carrier := {g | ∀ b, g • b ∈ Q ↔ b ∈ Q}
      mul_mem' := fun {g g'} a a' b => by rw [mul_smul, a, a']
      one_mem' := fun b => by rw [one_smul]
      inv_mem' := fun {g} a b => by rw [← a, smul_inv_smul] }
  have ex : ∀ g : G, ∃ u, u ∉ Q ∧ (g ∉ D → g • u ∈ Q) := fun g => by
    by_cases k : g ∈ D
    · exact ⟨1, (Ideal.ne_top_iff_one Q).1 hQ.ne_top, fun k' => (k' k).elim⟩
    by_contra z
    have aux_sym_7014 : ∀ b, g • b ∈ Q → b ∈ Q := fun b a => by_contra fun a' => z ⟨b, a', fun _ => a⟩
    have aux_sym_619 : ∀ (j : ℕ) b, g ^ j • b ∈ Q → b ∈ Q := fun j => by
      induction j with
      | zero => intro b a; rwa [pow_zero, one_smul] at a
      | succ j ih => intro b a; rw [pow_succ', mul_smul] at a; exact ih b (aux_sym_7014 _ a)
    refine k fun b => ⟨aux_sym_7014 b, fun a => aux_sym_619 (orderOf g - 1) _ ?_⟩
    rwa [← mul_smul, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one, one_smul]
  choose u u1 aux_sym_8753 using ex
  have aux_sym_10535 : ∀ {ι : Type} [Fintype ι] (f : ι → B), (∀ i, f i ∉ Q) → ∏ i, f i ∉ Q := fun f k a =>
    let ⟨i, _, b⟩ := Ideal.IsPrime.prod_mem_iff.1 a; k i b
  let v : B := ∏ δ : D, δ.1 • ∏ g, u g
  have v0 : v ∉ Q := aux_sym_10535 _ fun δ k => aux_sym_10535 u u1 ((δ.2 _).1 k)
  have v1 : ∀ g ∈ D, g • v = v := fun g k => by
    rw [Finset.smul_prod']
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨g, k⟩ : D)) _ _ fun δ => (mul_smul _ _ _).symm
  have v2 : ∀ g, g ∉ D → g • v ∈ Q := fun g k => by
    rw [Finset.smul_prod']
    refine Ideal.IsPrime.prod_mem_iff.2 ⟨1, Finset.mem_univ _, ?_⟩
    rw [OneMemClass.coe_one, one_smul, Finset.smul_prod']
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨g, Finset.mem_univ _, aux_sym_8753 g k⟩
  have aux_sym_1850 : ∀ (b : B) (g : G), g • ∑ g' : G, g' • b = ∑ g' : G, g' • b := fun b g => by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun δ => (mul_smul _ _ _).symm
  refine ⟨∑ g : G, g • (v * t), ∑ g : G, g • v, aux_sym_1850 _, aux_sym_1850 _, fun k => ?_, ?_⟩
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D),
      Q.add_mem_iff_left (sum_mem fun g a => v2 g (Finset.mem_filter.1 a).2),
      Finset.sum_congr rfl fun g a => v1 g (Finset.mem_filter.1 a).2, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card] at k
    obtain ⟨j, e⟩ := D.card_subgroup_dvd_card
    exact n (by rw [e, Nat.cast_mul]; exact Q.mul_mem_right _ ((hQ.mem_or_mem k).resolve_right v0))
  · rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine sum_mem fun g _ => ?_
    rw [smul_mul', ← mul_sub]
    by_cases k : g ∈ D
    · exact Q.mul_mem_left _ (by rw [← neg_sub]; exact neg_mem (h g k))
    · exact Q.mul_mem_right _ (v2 g k)

variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {A : Subgroup T.G}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ}

theorem aux_sym_363 (h : m.aux_sym_8606 V K π s p) (hp : p.Prime) (u : m.AuxNs417 V w) (l : m.AuxNs34 A) (n : ¬ p ∣ A.relIndex m.Γ) (t : m.B V A)
    {f f' : T.R} (a : f ∈ T.aux_sym_35 m.Γ) (a' : f' ∈ T.aux_sym_35 m.Γ) (aux_sym_1305 : f' ≠ 0) (k : w.valuation (T.ι t.1 ^ p - T.ι f / T.ι f') < 1) :
    ∃ b ∈ T.aux_sym_35 m.Γ, ∃ c ∈ T.aux_sym_35 m.Γ, w.valuation (T.ι t.1 - T.ι b / T.ι c) < 1 := by
  obtain ⟨G, _, _, _, q, qs, -, cd, ac⟩ := l.AuxNs334 V
  obtain ⟨Q, hQ, mQ⟩ := u.aux_sym_5619 A
  have h_step_45774 : ∀ b : m.B V A, T.ι b.1 ∈ w := fun b => u.int (m.aux_sym_7997.1 b.2).2
  have h_step_7399 : (p : m.B V A) ∈ Q := (mQ _).2 (by simpa using (u.alg_hom_complex_iff_lem_2 (p : aux_sym_4014)).2 (by simpa using h.aux_sym_4978.1))
  have h_step_46465 : (Nat.card G : m.B V A) ∉ Q := fun z => by
    obtain ⟨x, y, e⟩ := Nat.Coprime.cast (R := m.B V A) ((hp.coprime_iff_not_dvd (n := Nat.card G)).2 (cd ▸ n))
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 (e ▸ add_mem (Q.mul_mem_left _ h_step_7399) (Q.mul_mem_left _ z)))
  obtain ⟨c, hc, r, hr, c1, e⟩ := h.aux_decl_367 le_rfl u a a' aux_sym_1305 (by
    have := sub_mem (pow_mem (h_step_45774 t) p) ((w.valuation_le_one_iff _).1 k.le)
    rwa [sub_sub_cancel] at this)
  have up : ∀ y ∈ m.B V m.Γ, ∃ y' : m.B V A, y'.1 = y ∧ ∀ g : G, g • y' = y' := fun y z =>
    ⟨⟨y, m.aux_sym_7997.2 ⟨fun g x => (m.aux_sym_7997.1 z).1 g (l.le x), (m.aux_sym_7997.1 z).2⟩⟩, rfl, fun g => by
      obtain ⟨g, rfl⟩ := qs g
      rw [ac]; exact Subtype.ext ((m.aux_sym_7997.1 z).1 g g.2)⟩
  obtain ⟨c, rfl, c2⟩ := up c hc
  obtain ⟨r, rfl, r2⟩ := up r hr
  have i0 : T.ι f' ≠ 0 := (map_ne_zero_iff _ aux_injective_lem_259).2 aux_sym_1305
  have aux_sym_5336 : c * t ^ p - r ∈ Q := (mQ _).2 (by
    have e' := congrArg T.ι e
    rw [map_mul, map_mul] at e'
    have : T.ι (c * t ^ p - r).1 = T.ι c.1 * (T.ι t.1 ^ p - T.ι f / T.ι f') := by
      rw [mul_sub, ← mul_div_assoc, e', mul_div_cancel_right₀ _ i0]; simp
    rwa [this, map_mul, c1, one_mul])
  obtain ⟨b, d, aux_sym_6691, d2, d0, aux_sym_5555⟩ := aux_sym_79 Q h_step_46465 t fun g z => by
    have aux_sym_5555 := (z _).2 aux_sym_5336
    rw [smul_sub, smul_mul', smul_pow', c2, r2] at aux_sym_5555
    have aux_sym_3657 := sub_mem aux_sym_5555 aux_sym_5336
    rw [sub_sub_sub_cancel_right, ← mul_sub] at aux_sym_3657
    have aux_sym_9236 := (hQ.mem_or_mem aux_sym_3657).resolve_left fun y => ((mQ _).1 y).ne c1
    have aux_sym_4183 : (p : m.B V A) ∣ (g • t - t + t) ^ p - (g • t - t) ^ p - t ^ p := by
      obtain ⟨y, e⟩ := exists_add_pow_prime_eq hp (g • t - t) t
      rw [e, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
      simp only [mul_assoc, dvd_mul_right]
    rw [sub_add_cancel] at aux_sym_4183
    have aux_sym_7150 := sub_mem aux_sym_9236 (Q.mem_of_dvd aux_sym_4183 h_step_7399)
    exact hQ.mem_of_pow_mem p (by convert aux_sym_7150 using 1; ring)
  have aux_sym_9054 : ∀ y : m.B V A, (∀ g : G, g • y = y) → y.1 ∈ T.aux_sym_35 m.Γ := fun y z g x =>
    congrArg Subtype.val ((ac ⟨g, x⟩ y).symm.trans (z _))
  have d1 : w.valuation (T.ι d.1) = 1 := (aux_iff_lem_1376 w (h_step_45774 d)).2 (mt (mQ d).2 d0)
  have d3 : T.ι d.1 ≠ 0 := fun z => by simp [z] at d1
  refine ⟨_, aux_sym_9054 b aux_sym_6691, _, aux_sym_9054 d d2, ?_⟩
  have : T.ι t.1 - T.ι b.1 / T.ι d.1 = T.ι (d * t - b).1 / T.ι d.1 := by
    rw [eq_div_iff d3, sub_mul, div_mul_cancel₀ _ d3, mul_comm]; simp
  rw [this, map_div₀, d1, div_one]
  exact (mQ _).1 aux_sym_5555

theorem mem_of_alg_hom_lem_3 (Φ : T.R ≃ₐ[aux_sym_4014] T.R) {f : T.R} (a : f ∈ T.aux_sym_35 m.Γ) : T.ι (Φ f) ∈ aux_sym_10258 T ⊤ (aux_sym_5578 m Φ) :=
  m.aux_sym_4136 (V := ⊤) (K := ⊤) (S := (aux_sym_10258 T ⊤ (aux_sym_5578 m Φ)).toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
    (fun c k => Subfield.subset_closure ⟨_, .inl ⟨c, ⟨k, trivial⟩, rfl⟩, congrArg T.ι (Φ.commutes c).symm⟩)
    (fun i => Subfield.subset_closure ⟨_, .inr ⟨i, rfl⟩, rfl⟩) (m.aux_lem_30255 a)
theorem ne_zero_of_alg_hom_lem_4 (Φ : T.R ≃ₐ[aux_sym_4014] T.R) {y : T.Ω} (a : y ∈ aux_sym_10258 T K (aux_sym_5578 m Φ)) :
    ∃ f ∈ T.aux_sym_35 m.Γ, ∃ f' ∈ T.aux_sym_35 m.Γ, f' ≠ 0 ∧ y = T.ι (Φ f) / T.ι (Φ f') := by
  obtain ⟨b, hb, c, hc, rfl⟩ := Subfield.mem_closure_iff.1 a
  have le : Subring.closure (T.ι '' ((T.aux_sym_2745 ⊤ K : Set T.R) ∪ aux_sym_5578 m Φ)) ≤ (aux_sym_4831 m.Γ).toSubring.map (T.ι.comp (Φ : T.R →+* T.R)) :=
    Subring.closure_le.2 (by
      rintro _ ⟨_, (⟨c, -, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      exacts [⟨_, (aux_sym_4831 m.Γ).algebraMap_mem c, congrArg T.ι (Φ.commutes c)⟩, ⟨_, m.aux_sym_961 i, rfl⟩])
  obtain ⟨f, k, rfl⟩ := le hb
  obtain ⟨f', k', rfl⟩ := le hc
  by_cases z : f' = 0
  · exact ⟨0, (aux_sym_4831 m.Γ).zero_mem, 1, (aux_sym_4831 m.Γ).one_mem, one_ne_zero, by simp [z]⟩
  · exact ⟨f, k, f', k', z, rfl⟩

theorem aux_decl_448 (ins : auxDef_8308) (aux_sym_5807 : AuxNs4880) : auxDef_9282 := by
  intro T m m' V p s g Φ x cr sl N o aux_sym_10648 aux_sym_4629
  by_contra n
  obtain ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959⟩ := ins T m m' V p s g Φ cr
  obtain ⟨w, u', aux_sym_7014⟩ := aux_sym_5959 x sl
  obtain ⟨u, aux_sym_6360⟩ := aux_sym_4725 w u' aux_sym_7014
  obtain ⟨hp, K, π, s', -, h⟩ := cr.aux_sym_1573.2.2.1
  have l : m'.AuxNs34 (N ⊓ m'.Γ) := ⟨(T.up N o).2.1 _ m'.op.1, inf_le_right, by rwa [Subgroup.inf_subgroupOf_right]⟩
  have pb : ∀ y f, T.ev y (Φ.symm f) = T.ev (g⁻¹ • s⁻¹ • y) f := fun y f => by
    have := cr.pb.1 (g⁻¹ • s⁻¹ • y) (Φ.symm f)
    rw [Φ.apply_symm_apply, smul_inv_smul, smul_inv_smul] at this
    exact this.symm
  have fx : ∀ i, Φ.symm (m.z i) ∈ T.aux_sym_35 (N ⊓ m'.Γ) := fun i γ a => aux_eq_lem_11073 fun y => by
    rw [aux_eq_lem_303, pb, pb]
    conv_rhs => rw [← m.aux_sym_961 i _ (aux_sym_4629 γ a.1 a.2), aux_eq_lem_303]
    rw [← T.aux_sym_1126]
    simp only [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
  have ex : ∀ f, (T.ext Φ.toRingEquiv).toRingHom (T.ι f) = T.ι (Φ f) := fun f => aux_eq_lem_9955 _ f
  obtain ⟨K₁, π₁, r₁, -⟩ := aux_sym_5807.1 T V p _ hp h.aux_sym_4978.1 aux_sym_6360 0 Fin.elim0 Fin.elim0 fun i => i.elim0
  have H : ∀ i, ∃ y ∈ aux_sym_10258 T ⊤ (aux_sym_5578 m' Φ), w.valuation (T.ι (m.z i) - y) < 1 := fun i => by
    obtain ⟨a, ha, k⟩ := r₁.2.1 (T.ι (m.z i)) (Subfield.subset_closure ⟨_, .inr (.inr ⟨i, rfl⟩), rfl⟩) (u (aux_sym_5491 m V i)).1
    obtain ⟨f, hf, f', hf', aux_sym_1305, rfl⟩ := ne_zero_of_alg_hom_lem_4 Φ ha
    obtain ⟨b, hb, c, hc, k'⟩ := aux_sym_363 h hp u' l (by rwa [Subgroup.inf_relIndex_right]) ⟨_, m'.aux_sym_7997.2 ⟨fx i, aux_sym_7635 i⟩⟩ hf hf' aux_sym_1305
      (by rwa [aux_sym_6869, comap_iff_of_ring_hom_lem_10, map_sub, map_pow, map_div₀, ex, ex, ex, Φ.apply_symm_apply])
    rw [aux_sym_6869, comap_iff_of_ring_hom_lem_10, map_sub, map_div₀, ex, ex, ex, Φ.apply_symm_apply] at k'
    exact ⟨_, div_mem (mem_of_alg_hom_lem_3 Φ hb) (mem_of_alg_hom_lem_3 Φ hc), k'⟩
  choose y aux_sym_2778 y2 using H
  obtain ⟨K₂, π₂, r₂, h_step_28263⟩ := aux_sym_5807.1 T V p _ hp h.aux_sym_4978.1 aux_sym_6360 _ (fun _ => aux_sym_5578 m' Φ) (fun j => y ((Fintype.equivFin m.κ).symm j))
    fun j => aux_sym_2778 _
  obtain ⟨b, hb⟩ := r₂.2.2
  exact (y2 b).not_ge (hb _ (by simpa using h_step_28263 (Fintype.equivFin m.κ b)))

end aux_sym_6671.AuxNs64.AuxNs190
