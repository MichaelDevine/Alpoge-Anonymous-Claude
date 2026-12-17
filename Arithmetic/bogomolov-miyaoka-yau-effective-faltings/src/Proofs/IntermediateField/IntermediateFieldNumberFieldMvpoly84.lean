module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs6
public import Proofs.MvPolynomial.MvpolyIdealLocalizationEq3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1802.IntermediateFieldNumberFieldNs17
open NumberField MvPolynomial AuxNs3590
variable (S : AuxNs1802) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem alg_hom_aeval_of_mvpoly_lem {A B : Type} [CommRing A] [Algebra S.E A] [CommRing B] [Algebra S.k B] [Algebra S.E B]
    [IsScalarTower S.k S.E B] (f : A →ₐ[S.E] B) (z w : Fin (S.r + 1) → A) (p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    f (aeval (Sum.elim z w) (MvPolynomial.map (algebraMap S.k S.E) p)) =
      aeval (Sum.elim (fun l => f (z l)) fun l => f (w l)) p := by
  have e : (fun s => f (Sum.elim z w s)) = Sum.elim (fun l => f (z l)) fun l => f (w l) := by
    funext s
    cases s <;> rfl
  rw [← AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5, aeval_map_algebraMap, e]

theorem aux_lem_8981 {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K) (hi : Function.Injective i)
    (φ : A →ₐ[S.E] L) : ∃ J : AddSubgroup (S.G.AuxStruct13 K × S.G.AuxStruct13 L),
      (∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.AuxNs346 (fun l => i (z l)) ∧ p.AuxNs346 fun l => φ (z l)) ∧
      ∀ c, (S.const K c, S.const L c) ∈ J := by
  let s : Set (S.G.AuxStruct13 K × S.G.AuxStruct13 L) :=
    {x | ∃ z : Fin (S.r + 1) → A, x.1.AuxNs346 (fun l => i (z l)) ∧ x.2.AuxNs346 fun l => φ (z l)}
  have hc : ∀ c, (S.const K c, S.const L c) ∈ s := by
    intro c
    refine ⟨fun l => algebraMap S.E A (c.1.rep l), ?_, ?_⟩
    · have := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (AuxStruct13.aux_lem_21389 c)
      simpa [AuxNs1802.const, AlgHom.commutes] using this
    · have := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (AuxStruct13.aux_lem_21389 c)
      simpa [AuxNs1802.const, AlgHom.commutes] using this
  have hsub : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ s := by
    rintro ⟨P, p⟩ ⟨z, hPz, hpz⟩ ⟨Q, q⟩ ⟨w, h_step_37359, hqw⟩
    obtain ⟨j, l, hjl⟩ := S.G.complete L p q _ _ hpz hqw
    let v : Fin (S.r + 1) → A := fun m => aeval (Sum.elim z w) (MvPolynomial.map (algebraMap S.k S.E) (S.G.law j m))
    have aux_sym_8036 : aeval (Sum.elim (fun l => i (z l)) fun l => i (w l)) (S.G.law j l) ≠ 0 := by
      rw [← alg_hom_aeval_of_mvpoly_lem]
      intro h0
      apply hjl
      rw [← alg_hom_aeval_of_mvpoly_lem, hi (h0.trans (map_zero i).symm), map_zero]
    refine ⟨v, ?_, ?_⟩
    · have := S.G.sound K P Q _ _ hPz h_step_37359 j l aux_sym_8036
      simp only [← alg_hom_aeval_of_mvpoly_lem] at this
      exact this
    · have := S.G.sound L p q _ _ hpz hqw j l hjl
      simp only [← alg_hom_aeval_of_mvpoly_lem] at this
      exact this
  refine ⟨AddSubgroup.ofSub s ⟨_, hc 0⟩ fun x hx y hy => by rw [← sub_eq_add_neg]; exact hsub x hx y hy,
    fun P p => Iff.rfl, hc⟩

private theorem aux_mem_lem_395 {P : S.G.AuxStruct13 K} {p : S.G.AuxStruct13 L} (h : P.AuxNs3351 S.E p) :
    ∃ J : AddSubgroup (S.G.AuxStruct13 K × S.G.AuxStruct13 L), (P, p) ∈ J ∧ (∀ c, (S.const K c, S.const L c) ∈ J) ∧
      ∀ Q q, (Q, q) ∈ J → Q.AuxNs3351 S.E q := by
  obtain ⟨b, ξ, x, h_step_39708, hpx, -, -, hs⟩ := h.aux_lem_7012 S.homogeneous
  obtain ⟨φ, hφ⟩ := AuxNs6160.mvpoly_alg_hom_eq_lem_9 (E := S.E) ξ x hs
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨J, aux_sym_5952, hc⟩ := aux_lem_8981 S A.val Subtype.val_injective φ
  refine ⟨J, (aux_sym_5952 P p).2 ⟨fun l => ⟨ξ l, X l, aeval_X ξ l⟩, h_step_39708, ?_⟩, hc, fun Q q hQ => ?_⟩
  · convert hpx using 1
    funext l
    exact hφ l
  · obtain ⟨z, h1, h2⟩ := (aux_sym_5952 Q q).1 hQ
    exact AuxStruct13.aux_sym_1130 A.val Subtype.val_injective φ z h1 h2

theorem aux_lem_25160 {P : S.G.AuxStruct13 K} {p : S.G.AuxStruct13 L} (h : P.AuxNs3351 S.E p) (n : ℤ) :
    (n • P).AuxNs3351 S.E (n • p) := by
  obtain ⟨J, hP, -, aux_sym_5952⟩ := aux_mem_lem_395 S h
  exact aux_sym_5952 _ _ (J.zsmul_mem hP n)

theorem aux_lem_4870 {P : S.G.AuxStruct13 K} {p : S.G.AuxStruct13 L} (h : P.AuxNs3351 S.E p) (c : S.G.AuxStruct13 S.E) :
    (P + S.const K c).AuxNs3351 S.E (p + S.const L c) := by
  obtain ⟨J, hP, hc, aux_sym_5952⟩ := aux_mem_lem_395 S h
  exact aux_sym_5952 _ _ (J.add_mem hP (hc c))

private theorem aeval_iff_of_mvpoly_lem_7 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.AuxStruct13 M}
    {x y : Fin (S.r + 1) → M} (hx : P.AuxNs346 x) (hy : P.AuxNs346 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.aux_lem_11091 hy
  rw [AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem aux_iff_lem_537 (P : S.G.AuxStruct13 K) (δ : S.G.AuxStruct13 L) :
    S.mvpolyAevalDef_87 (S.aux_sym_2671 P) δ ↔ P.AuxNs3351 S.E δ := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  refine ⟨fun h q e hq h0 => h q e hq fun p hp => hp q e hq h0, fun h_step_47915 q e hq h_step_17180 => h_step_47915 q e hq ?_⟩
  obtain ⟨o, ξ, ho, hξ⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous P
  rw [aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 P) hξ hq]
  let I := RingHom.ker (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K)
  have hmem : q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    intro x hx
    have hxo : x o = 1 := by
      have := hx (X o - 1) (by simp [I, ho.2.1])
      simpa [sub_eq_zero] using this
    have hρ : ∀ i, aeval x (S.ρ i) = 0 := fun i => by
      have := hx (MvPolynomial.map (algebraMap S.k S.E) (S.ρ i))
        (by simp only [I, RingHom.mem_ker, AlgHom.coe_toRingHom, aeval_map_algebraMap]; exact ho.2.2 i)
      rwa [aeval_map_algebraMap] at this
    obtain ⟨p, hp⟩ := AuxStruct13.aux_sym_4080 S.homogeneous hρ ⟨o, ho.1, by rw [hxo]; exact one_ne_zero⟩
    have hPp : P.AuxNs3351 S.E p :=
      (AuxStruct13.mvpoly_aeval_iff_lem_9 hξ hp ho.2.1 hxo).2 fun q' hq' => hx q' hq'
    exact (aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 p) hp hq).1 (h_step_17180 p hPp)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨n, hn⟩ := hmem
  have : (aeval ξ q) ^ n = 0 := by
    rw [← map_pow]
    exact hn
  exact IsReduced.eq_zero _ ⟨n, this⟩

theorem aux_lem_2460 (P : S.G.AuxStruct13 K) : ∃ (K₀ : IntermediateField S.E K) (P₀ : S.G.AuxStruct13 K₀),
    S.AuxNs48 P₀ ∧ S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀ = P := by
  obtain ⟨o, ξ, ho, hP⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous P
  let K₀ := IntermediateField.adjoin S.E (Set.range ξ)
  let h_step_30717 : Fin (S.r + 1) → K₀ := fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have h_step_48948 : S.ω.auxDef_5983 o h_step_30717 := by
    refine ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.val_injective ?_⟩
    have := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (K₀.val.restrictScalars S.k) h_step_30717 (S.ρ i)
    exact this.symm.trans (ho.2.2 i)
  obtain ⟨P₀, hP₀⟩ := AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous h_step_48948.2.2 ⟨o, ho.1, by rw [h_step_48948.2.1]; exact one_ne_zero⟩
  refine ⟨K₀, P₀, ⟨o, h_step_30717, h_step_48948, hP₀, ?_⟩, AuxStruct13.AuxNs346.ext (S.G.aux_lem_17408 S.homogeneous _ hP₀) hP⟩
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem AuxNs48.aux_sym_5582 {P : S.G.AuxStruct13 K} (h : S.AuxNs48 P) {ξ : Fin (S.r + 1) → K} (hξ : P.AuxNs346 ξ) :
    IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := by
  obtain ⟨o, η, ho, hη, htop⟩ := h
  obtain ⟨u, hu, h_step_2896⟩ := hξ.aux_lem_11091 hη
  have hu' : u = (ξ o)⁻¹ := by
    have := congrFun h_step_2896 o
    simp only [ho.2.1, Pi.smul_apply, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
  rintro _ ⟨l, rfl⟩
  rw [h_step_2896, Pi.smul_apply, smul_eq_mul, hu']
  exact mul_mem (inv_mem (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩))
    (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)

theorem eq_of_alg_hom_lem_17 (f : K →ₐ[S.E] L) (P : S.G.AuxStruct13 K) :
    S.aux_sym_2671 (S.G.map S.homogeneous (f.restrictScalars S.k) P) = S.aux_sym_2671 P := by
  have h1 : P.AuxNs3351 S.E (S.G.map S.homogeneous (f.restrictScalars S.k) P) :=
    AuxStruct13.aux_sym_1130 (AlgHom.id S.E K) Function.injective_id f P.1.rep (AuxStruct13.aux_lem_21389 P)
      (S.G.aux_lem_17408 S.homogeneous _ (AuxStruct13.aux_lem_21389 P))
  have h2 : (S.G.map S.homogeneous (f.restrictScalars S.k) P).AuxNs3351 S.E P :=
    AuxStruct13.aux_sym_1130 f f.toRingHom.injective (AlgHom.id S.E K) P.1.rep
      (S.G.aux_lem_17408 S.homogeneous _ (AuxStruct13.aux_lem_21389 P)) (AuxStruct13.aux_lem_21389 P)
  ext p
  exact ⟨fun h => h1.trans h, fun h => h2.trans h⟩

theorem AuxNs48.eq_of_alg_hom_lem_3 {P : S.G.AuxStruct13 K} (h : S.AuxNs48 P) {f g : K →ₐ[S.E] L}
    (hfg : S.G.map S.homogeneous (f.restrictScalars S.k) P = S.G.map S.homogeneous (g.restrictScalars S.k) P) :
    f = g := by
  obtain ⟨o, ξ, ho, hξ, htop⟩ := h
  have h1 := S.G.aux_lem_17408 S.homogeneous (f.restrictScalars S.k) hξ
  have h2 := S.G.aux_lem_17408 S.homogeneous (g.restrictScalars S.k) hξ
  rw [hfg] at h1
  obtain ⟨u, -, he⟩ := h1.aux_lem_11091 h2
  have hu : u = 1 := by
    have := congrFun he o
    simp only [ho.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one] at this
    exact this.symm
  have h_step_39477 : ∀ l, f (ξ l) = g (ξ l) := fun l => by
    have := congrFun he l
    simp only [hu, one_smul] at this
    exact this.symm
  have hle : Algebra.adjoin S.E (Set.range ξ) ≤ AlgHom.equalizer f g :=
    Algebra.adjoin_le fun x hx => by obtain ⟨l, rfl⟩ := hx; exact h_step_39477 l
  ext z
  have hz : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  rw [map_div₀, map_div₀, (hle ha : f a = g a), (hle hb : f b = g b)]

theorem AuxNs48.alg_hom_eq_lem_17 {P : S.G.AuxStruct13 K} (h : S.AuxNs48 P) {Q : S.G.AuxStruct13 L} (hPQ : P.AuxNs3351 S.E Q)
    (hQP : Q.AuxNs3351 S.E P) : ∃ f : K →ₐ[S.E] L, S.G.map S.homogeneous (f.restrictScalars S.k) P = Q := by
  obtain ⟨o, ξ, ho, hξ, htop⟩ := h
  have hy0 : Q.1.rep o ≠ 0 := hQP.aux_sym_356 (AuxStruct13.aux_lem_21389 Q) hξ (by rw [ho.2.1]; exact one_ne_zero)
  let y := (Q.1.rep o)⁻¹ • Q.1.rep
  have h_step_34435 : Q.AuxNs346 y := (AuxStruct13.aux_lem_21389 Q).smul (inv_ne_zero hy0)
  have hyo : y o = 1 := by simp [y, hy0]
  have h1 := (AuxStruct13.mvpoly_aeval_iff_lem_9 hξ h_step_34435 ho.2.1 hyo).1 hPQ
  have h2 := (AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_34435 hξ hyo ho.2.1).1 hQP
  obtain ⟨φ, hφ⟩ := AuxNs6160.mvpoly_alg_hom_eq_lem_9 (E := S.E) ξ y h1
  let T := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  let gen : Fin (S.r + 1) → T := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, q, hq⟩ ha
    have aux_sym_1068 : (⟨a, q, hq⟩ : T) = aeval gen q :=
      Subtype.ext (hq.symm.trans (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 T.val gen q))
    rw [aux_sym_1068, ← AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5] at ha
    have hy : (fun l => φ (gen l)) = y := funext hφ
    have hq : aeval y q = 0 := by rw [← hy]; exact ha
    rw [aux_sym_1068]
    exact Subtype.ext ((AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 T.val gen q).symm.trans (h2 q hq))
  haveI : IsFractionRing T K := IsFractionRing.of_field T K fun z => by
    have hz : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := htop ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨IsFractionRing.liftAlgHom (K := K) hinj, AuxStruct13.AuxNs346.ext (S.G.aux_lem_17408 S.homogeneous _ hξ) ?_⟩
  convert h_step_34435 using 1
  funext l
  exact (IsFractionRing.lift_algebraMap hinj (gen l)).trans (hφ l)

end AuxNs3019.AuxNs3294.AuxNs1802.IntermediateFieldNumberFieldNs17
