import Proofs.Polynomial.PolyTraceSubmoduleDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.K.AuxStruct196
open MvPolynomial Matrix
def auxDef_3462 (k : Type) [Field k] (b : ℕ) (h : ℕ → ℕ) : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R
  (M : Matrix μ ν (MvPolynomial σ k)), b ≤ R → Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, (M i j).totalDegree ≤ R) →
    ∀ x, M *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {y | M *ᵥ y = 0 ∧ ∀ j, (y j).totalDegree ≤ h R}
def aux_sym_212 (h : ℕ → ℕ) (g : ℕ) : ℕ := h (((2 * g + 1) ^ g + 1) ^ 2 + 2 * g) + g
section
variable {k σ : Type} [Field k] {g g₀ b : ℕ} {h : ℕ → ℕ} {I J T : Ideal (MvPolynomial σ k)} {e q : MvPolynomial σ k}
def aux_sym_9917 (g : ℕ) (I : Ideal (MvPolynomial σ k)) : Prop := I ≤ Ideal.span {p | p ∈ I ∧ p.totalDegree ≤ g}
theorem aux_sym_9917.mono (a : aux_sym_9917 g I) (l : g ≤ g₀) : aux_sym_9917 g₀ I := by
  exact le_trans a (Ideal.span_mono fun p m => ⟨m.1, m.2.trans l⟩)
theorem mvpoly_ideal_lem_21 : aux_sym_9917 g (⊤ : Ideal (MvPolynomial σ k)) := by
  exact ((Ideal.eq_top_iff_one _).2 (Ideal.subset_span (by simp))).ge
theorem aux_sym_9917.aux_sym_8248 (a : aux_sym_9917 g I) (he : e.totalDegree ≤ g₀) (hq : q.totalDegree ≤ g₀) : aux_sym_9917 (g₀ + g) (Ideal.span {e} * I ⊔ Ideal.span {q}) := by
  refine sup_le ((Ideal.mul_mono_right a).trans ?_) (Ideal.span_mono (Set.singleton_subset_iff.2
    ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton_self q), hq.trans (Nat.le_add_right _ _)⟩))
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨_, rfl, p, m, rfl⟩
  exact ⟨Ideal.mem_sup_left (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) m.1), (totalDegree_mul _ _).trans (add_le_add he m.2)⟩
variable [Fintype σ]
theorem aux_sym_9917.fin (a : aux_sym_9917 g I) : ∃ m ≤ (g + 1) ^ Fintype.card σ, ∃ p : Fin m → MvPolynomial σ k, (∀ i, (p i).totalDegree ≤ g) ∧
    Ideal.span (Set.range p) = I := by
  classical
  let V := Submodule.span k {p | p ∈ I ∧ p.totalDegree ≤ g}
  have l : V ≤ restrictTotalDegree σ k g := Submodule.span_le.2 fun p m => (mem_restrictTotalDegree _ _ _).2 m.2
  let f : V →ₗ[k] (σ → Fin (g + 1)) → k := LinearMap.pi fun μ => lcoeff k (Finsupp.equivFunOnFinite.symm fun i => μ i) ∘ₗ V.subtype
  have i : Function.Injective f := (injective_iff_map_eq_zero _).2 fun p z => Subtype.ext (MvPolynomial.ext _ _ fun μ => by_contra fun n => n (by
    have := congrFun z fun i => ⟨μ i, Nat.lt_succ_of_le ((monomial_le_degreeOf i (mem_support_iff.2 n)).trans
      ((degreeOf_le_totalDegree _ i).trans ((mem_restrictTotalDegree _ _ _).1 (l p.2))))⟩
    simpa [f] using this))
  have := Module.Finite.of_injective f i
  obtain ⟨p, p1, p2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq k {p | p ∈ I ∧ p.totalDegree ≤ g}
  refine ⟨_, (LinearMap.finrank_le_finrank_of_injective i).trans (by simp), p, fun i => (p1 i).2,
    le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => (p1 i).1)) (le_trans a (Ideal.span_le.2 fun x m => ?_))⟩
  exact Submodule.span_le_restrictScalars k _ _ (p2.ge (Submodule.subset_span m))
theorem aux_decl_406 (H : auxDef_3462 k b h) {α : Type} [Fintype α] {q : α → MvPolynomial σ k} {I : α → Ideal (MvPolynomial σ k)} {R : ℕ}
    (hq : ∀ a, (q a).totalDegree ≤ g) (hI : ∀ a, aux_sym_9917 g (I a)) (aux_sym_5952 : ∀ y, y ∈ J ↔ ∀ a, y * q a ∈ I a) (r1 : b ≤ R)
    (r2 : Fintype.card σ ≤ R) (aux_sym_1252 : g ≤ R) (aux_sym_8663 : Fintype.card α * (g + 1) ^ Fintype.card σ + 1 ≤ R) : aux_sym_9917 (h R) J := by
  classical
  choose m m1 p p1 p2 using fun a => (hI a).fin
  let M : Matrix α (Option (Σ a, Fin (m a))) (MvPolynomial σ k) := fun a o => o.elim (q a) fun c => if c.1 = a then -p c.1 c.2 else 0
  have e : ∀ x, M *ᵥ x = 0 ↔ ∀ a, ∑ i, x (some ⟨a, i⟩) * p a i = x none * q a := fun x => funext_iff.trans (forall_congr' fun a => by
    rw [eq_comm (b := _ * _)]
    simp [M, mulVec, dotProduct, Fintype.sum_sigma, add_neg_eq_zero, mul_comm])
  intro y hy
  choose c hc using fun a => Ideal.mem_span_range_iff_exists_fun.1 ((p2 a).ge ((aux_sym_5952 y).1 hy a))
  refine (Submodule.span_le (p := Submodule.comap (LinearMap.proj (φ := fun _ => MvPolynomial σ k) none)
    (Ideal.span {p | p ∈ J ∧ p.totalDegree ≤ h R}))).2
    (fun x m => Ideal.subset_span (show x none ∈ J ∧ _ from ⟨(aux_sym_5952 _).2 fun a => (p2 a).le
      (Ideal.mem_span_range_iff_exists_fun.2 ⟨_, (e x).1 m.1 a⟩), m.2 none⟩))
    (H σ _ _ R M r1 r2 ?_ (fun a o => le_trans ?_ aux_sym_1252) (fun o => o.elim y fun i => c i.1 i.2) ((e _).2 hc))
  · rw [Fintype.card_option, Fintype.card_sigma]
    exact le_trans (Nat.succ_le_succ (by simpa using Finset.sum_le_card_nsmul Finset.univ m _ fun a _ => m1 a)) aux_sym_8663
  · cases o
    · exact hq a
    · simp only [M, Option.elim]
      split_ifs
      exacts [(totalDegree_neg _).le.trans (p1 _ _), Nat.zero_le _]
theorem of_mvpoly_ideal_lem_24 (H : auxDef_3462 k b h) {U : Ideal (MvPolynomial σ k)} (hI : aux_sym_9917 (g + g) I) (aux_sym_5952 : aux_sym_9917 g J) (hT : aux_sym_9917 (g + g) T)
    (hU : ∀ y, y ∈ U ↔ y ∈ I ∧ ∀ w ∈ J, y * w ∈ T) (r1 : b ≤ g) (r2 : Fintype.card σ ≤ g) : aux_sym_9917 (aux_sym_212 h g) U := by
  obtain ⟨m, m1, p, p1, rfl⟩ := (aux_sym_5952.mono (Nat.le_add_left g g)).fin
  have := Nat.pow_le_pow_right (show 0 < g + g + 1 by omega) r2
  refine (aux_decl_406 (α := Option (Fin m)) (q := fun o => o.elim 1 p) (I := fun o => o.elim I fun _ => T) H
    (fun o => by cases o; exacts [by simp, p1 _]) (fun o => by cases o; exacts [hI, hT]) (fun y => ?_) (by omega) (by omega) (by omega)
    ?_).mono (Nat.le_add_right _ _)
  · rw [hU, Option.forall]
    exact and_congr (by simp) ⟨fun a i => a _ (Ideal.subset_span ⟨i, rfl⟩), fun a =>
      (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft _ y) T)).2 (Set.range_subset_iff.2 a)⟩
  · rw [Fintype.card_option, Fintype.card_fin, two_mul]
    nlinarith [Nat.mul_le_mul (Nat.succ_le_succ (m1.trans this)) this]

variable {S L : Type} [CommRing S] [Field L] [Algebra S L] [IsNoetherianRing S] {A' : Type} [CommRing A'] {ι : A' →+* S} {N : ℕ}
  (π : MvPolynomial σ k →+* S) {d : MvPolynomial σ k}
def aux_decl_411 (e : MvPolynomial σ k) (W : Submodule S L) : Ideal (MvPolynomial σ k) :=
  Ideal.comap π (W.comap (LinearMap.toSpanSingleton S L (algebraMap S L (π e))⁻¹))
theorem of_mvpoly_card_lem_7 (H : auxDef_3462 k b h) (aux_sym_6786 : Function.Surjective π) (ke : ∀ p, π p = 0 ↔ q ∣ p) (r : aux_sym_6687 L (π e) (π d) ι N)
    (g1 : q.totalDegree ≤ g₀) (g2 : d.totalDegree + e.totalDegree ≤ g₀) (aux_sym_8244 : b ≤ g₀) (aux_sym_10718 : Fintype.card σ ≤ g₀) :
    aux_sym_9917 ((aux_sym_212 h)^[2 * N] g₀) (aux_decl_411 π e (integralClosure S L).toSubmodule) := by
  have n0 := r.aux_decl_457
  have aux_sym_6466 : ∀ (W : Submodule S L) p, p ∈ aux_decl_411 π e W ↔ algebraMap S L (π p) / algebraMap S L (π e) ∈ W := fun W p => by
    rw [div_eq_mul_inv, ← Algebra.smul_def]; rfl
  have aux_sym_8248 : ∀ e (I : Ideal _) w, w ∈ Ideal.span {e} * I ⊔ Ideal.span {q} ↔
      ∃ p ∈ I, algebraMap S L (π e) * algebraMap S L (π p) = algebraMap S L (π w) := fun e I w => by
    simp only [← map_mul, r.inj.eq_iff, Submodule.mem_sup, Ideal.mem_span_singleton_mul, Ideal.mem_span_singleton, ← ke]
    exact ⟨by rintro ⟨_, ⟨p, m, rfl⟩, z, z0, rfl⟩; exact ⟨p, m, by rw [map_add, z0, add_zero]⟩, fun ⟨p, m, a⟩ =>
      ⟨_, ⟨p, m, rfl⟩, w - e * p, by rw [map_sub, a, sub_self], add_sub_cancel _ _⟩⟩
  have rep : ∀ x : L, IsIntegral S x → ∃ p, algebraMap S L (π p) / algebraMap S L (π e) = x := fun x m => by
    obtain ⟨p, a⟩ := aux_sym_6786.exists.1 (r.aux_sym_538 x m)
    exact ⟨p, by rw [a, Algebra.smul_def, mul_div_cancel_left₀ _ n0]⟩
  rw [← r.top]
  suffices ∀ i, g₀ ≤ (aux_sym_212 h)^[2 * i] g₀ ∧ aux_sym_9917 ((aux_sym_212 h)^[2 * i] g₀) (aux_decl_411 π e (Or (π e) (π d) i : Subalgebra S L).toSubmodule) from (this N).2
  intro i
  induction i with
  | zero =>
    refine ⟨le_rfl, (congrArg (aux_sym_9917 g₀) (Ideal.ext fun w => ?_)).mpr ((mvpoly_ideal_lem_21 (g := 0)).aux_sym_8248 (e := e) (by omega) g1)⟩
    rw [aux_sym_6466, aux_sym_8248]
    refine Algebra.mem_bot.trans (aux_sym_6786.exists.trans (exists_congr fun p => ?_))
    rw [eq_div_iff n0, mul_comm]
    simp
  | succ i ih =>
    rw [mul_add, Function.iterate_succ_apply', Function.iterate_succ_apply', subalgebra_eq_lem]
    have l := r.aux_le_lem_5 i
    generalize (Or (π e) (π d) i : Subalgebra S L) = O at ih l
    generalize (aux_sym_212 h)^[2 * i] g₀ = g at ih
    have u : ∀ g, g ≤ aux_sym_212 h g := fun g => Nat.le_add_left _ _
    have v := ih.1.trans (u g)
    have h1 : aux_sym_9917 (aux_sym_212 h g) (aux_decl_411 π e (aux_sym_7276 (π e) (π d) O)) := of_mvpoly_ideal_lem_24 H (ih.2.mono (by omega)) ih.2
      (mvpoly_ideal_lem_21.aux_sym_8248 (e := d * e) (q := q) ((totalDegree_mul _ _).trans (by omega)) (by omega)) (fun y => by
        have k : ∀ w, (∃ s, π d • algebraMap S L s = π e • (algebraMap S L (π y) / algebraMap S L (π e) *
            (algebraMap S L (π w) / algebraMap S L (π e)))) ↔ y * w ∈ Ideal.span {d * e} * ⊤ ⊔ Ideal.span {q} := fun w => by
          rw [aux_sym_8248]
          refine aux_sym_6786.exists.trans (exists_congr fun p => ?_)
          simp only [Algebra.smul_def, map_mul, Submodule.mem_top, true_and]
          rw [← mul_assoc, mul_div_cancel₀ _ n0, mul_div_assoc', eq_div_iff n0, mul_right_comm]
        simp only [aux_sym_6466, ← k]
        exact and_congr_right fun _ => ⟨fun a w m => a _ m, fun a x m => (rep x (l m)).elim fun w z => z ▸ a w (z.symm ▸ m)⟩)
      (by omega) (by omega)
    refine ⟨v.trans (u _), of_mvpoly_ideal_lem_24 H mvpoly_ideal_lem_21 h1 (h1.aux_sym_8248 (e := e) (q := q) (by omega) (by omega)) (fun y => ?_) (by omega) (by omega)⟩
    simp only [aux_sym_6466, aux_sym_8248, map_mul, Submodule.mem_top, true_and]
    refine ⟨fun a w m => ?_, fun a x m => ?_⟩
    · obtain ⟨p, z⟩ := rep _ (l (a _ m).1)
      refine ⟨p, by rw [z]; exact a _ m, ?_⟩
      field_simp at z
      linear_combination z
    · obtain ⟨w, rfl⟩ := rep x (l m.1)
      obtain ⟨p, p1, p2⟩ := a w m
      rwa [div_mul_div_comm, ← p2, mul_div_mul_left _ _ n0]
end

section
variable {A S : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing S] [IsDomain S] [Algebra A S]
theorem aux_sym_3042 [FaithfulSMul A S] {q : Polynomial A} (m : q.Monic) (i : Irreducible q) {u : S} (h : q.aeval u = 0) : minpoly A u = q := by
  have k : IsIntegral A u := ⟨q, m, h⟩
  exact Polynomial.eq_of_monic_of_associated (minpoly.monic k) m
    ((minpoly.irreducible k).associated_of_dvd i (minpoly.isIntegrallyClosed_dvd k h))
attribute [local instance] FractionRing.liftAlgebra in
theorem aux_sym_3555 [Algebra ℚ A] (pb : PowerBasis A S) {A' : Type} [CommRing A'] [IsDomain A'] (ψ : A ≃+* Polynomial A') {D d : A} (aux_sym_1403 : (ψ D).Monic)
    {μ m : ℕ} (hμ : (ψ D).natDegree ≤ μ) (r : IsRadical d) (d1 : d ∣ D) (d2 : D ∣ d ^ m) (d0 : d ≠ 0) {𝒟 : S}
    (h_step_24746 : 𝒟 = (minpoly A pb.gen).derivative.aeval pb.gen) (d3 : 𝒟 ∣ algebraMap A S D) :
    aux_sym_6687 (FractionRing S) 𝒟 (algebraMap A S d) ((algebraMap A S).comp (ψ.symm.toRingHom.comp Polynomial.C)) (pb.dim * μ) := by
  have := Module.Free.of_basis pb.basis
  have := pb.finite
  have : CharZero A := algebraRat.charZero A
  let K := FractionRing A
  let L := FractionRing S
  let ι := IsScalarTower.toAlgHom A S L
  have ii : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have iA := FaithfulSMul.algebraMap_injective A S
  have aux_sym_1531 : algebraMap A S D ≠ 0 := (map_ne_zero_iff _ iA).2 fun z => aux_sym_1403.ne_zero (by rw [z, map_zero])
  have n0 := (map_ne_zero_iff _ ii).2 (ne_zero_of_dvd_ne_zero aux_sym_1531 d3)
  have it : ∀ s, IsIntegral A (algebraMap S L s) := fun s => (Algebra.IsIntegral.isIntegral s).map ι
  have t1 : Algebra.adjoin A {algebraMap S L pb.gen} = ι.range := by
    rw [← Algebra.map_top, ← pb.adjoin_gen_eq_top, AlgHom.map_adjoin_singleton]; rfl
  have aux_sym_8421 : Algebra.adjoin K {algebraMap S L pb.gen} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (it _).tower_top.isAlgebraic]
    have t2 := fun s => t1.ge.trans (Algebra.adjoin_le (S := (IntermediateField.adjoin K {algebraMap S L pb.gen}).toSubalgebra.restrictScalars A)
      (Set.singleton_subset_iff.2 (IntermediateField.mem_adjoin_simple_self K _))) ⟨s, rfl⟩
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) x
    exact IntermediateField.div_mem _ (t2 a) (t2 b)
  have du : ∀ x : L, (∀ s, ∃ t, algebraMap A K t = Algebra.trace K L (x * algebraMap S L s)) ↔ ∃ s, algebraMap S L s = 𝒟 • x := fun x => by
    have e := SetLike.ext_iff.1 (traceForm_dualSubmodule_adjoin A K aux_sym_8421 (it _)) x
    rw [minpoly.isIntegrallyClosed_eq_field_fractions K L (Algebra.IsIntegral.isIntegral (R := A) pb.gen), Polynomial.derivative_map,
      Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply, ← h_step_24746, t1, LinearMap.BilinForm.mem_dualSubmodule,
      Submodule.mem_smul_pointwise_iff_exists] at e
    refine ⟨fun a => ?_, fun ⟨s, a⟩ w => Submodule.mem_one.1 (e.2 ⟨_, ⟨s, rfl⟩, ?_⟩ _ ⟨w, rfl⟩)⟩
    · obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := e.1 (by rintro _ ⟨s, rfl⟩; exact Submodule.mem_one.2 (a s))
      exact ⟨s, by rw [Algebra.smul_def, smul_eq_mul, mul_inv_cancel_left₀ n0]; rfl⟩
    · exact (inv_mul_eq_iff_eq_mul₀ n0).2 (a.trans (Algebra.smul_def _ _))
  have δ0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 d0
  have aux_sym_4684 : ∀ x : L, (∀ s, ∃ t, algebraMap A K (d * t) = Algebra.trace K L (x * algebraMap S L s)) ↔
      ∃ s, algebraMap A S d • algebraMap S L s = 𝒟 • x := fun x => by
    have := du ((algebraMap A K d)⁻¹ • x)
    simp only [smul_mul_assoc, map_smul, Algebra.smul_def 𝒟, mul_smul_comm, eq_inv_smul_iff₀ δ0, algebraMap_smul] at this
    simpa only [algebraMap_smul, map_mul, Algebra.smul_def 𝒟, Algebra.smul_def (A := K) d] using this
  have aux_sym_3308 : ∀ s, algebraMap A S D ∣ s ↔ ∀ i, ψ (pb.basis.repr s i) %ₘ ψ D = 0 := fun s => by
    simp only [Polynomial.modByMonic_eq_zero_iff_dvd aux_sym_1403, map_dvd_iff]
    refine ⟨by rintro ⟨c, rfl⟩ i; rw [← Algebra.smul_def, map_smul]; exact dvd_mul_right _ _, fun a => ?_⟩
    rw [← pb.basis.sum_repr s]
    exact Finset.dvd_sum fun i _ => by rw [Algebra.smul_def]; exact (map_dvd _ (a i)).mul_right _
  have aux_sym_5381 : ∀ a s i, ψ (pb.basis.repr (((algebraMap A S).comp (ψ.symm.toRingHom.comp Polynomial.C)) a * s) i) =
      a • ψ (pb.basis.repr s i) := fun a s i => by
    rw [RingHom.comp_apply, ← Algebra.smul_def, map_smul, Polynomial.smul_eq_C_mul]
    simp
  have s0 : ∀ a ≠ 0, ∀ s e, e ∣ algebraMap A S D → e ∣ ((algebraMap A S).comp (ψ.symm.toRingHom.comp Polynomial.C)) a * s → e ∣ s := by
    rintro a a0 s e ⟨e', f⟩ k
    refine (mul_dvd_mul_iff_right (right_ne_zero_of_mul (f ▸ aux_sym_1531))).1 (f ▸ (aux_sym_3308 _).2 fun i => (smul_eq_zero.1 ?_).resolve_left a0)
    rw [← Polynomial.smul_modByMonic, ← aux_sym_5381]
    exact (aux_sym_3308 _).1 (by rw [f, ← mul_assoc]; exact mul_dvd_mul_right k _) i
  refine ⟨ii, ⟨ne_zero_of_dvd_ne_zero aux_sym_1531 d3, (map_ne_zero_iff _ iA).2 d0⟩, fun x a => (du x).1 fun s =>
    IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace ((isIntegral_trans _ a).mul (it s))),
    fun x b M a c e => (aux_sym_4684 x).1 fun s => aux_sym_10342 d0 r (M := M) ((isIntegral_trans _ a).mul (it s)) ((isIntegral_trans _ c).mul ((it s).pow M))
      (by rw [mul_pow, e, algebraMap_smul, smul_mul_assoc]), fun x a c => ?_, ⟨m, d3.trans (by rw [← map_pow]; exact map_dvd _ d2)⟩,
    fun a a0 s => ⟨s0 a a0 s _ d3, s0 a a0 s _ (map_dvd _ d1)⟩, fun x => ?_⟩
  · obtain ⟨b, M, aux_sym_8407, aux_sym_6691⟩ := aux_sym_7983 (K := K) d0 (isIntegral_trans _ a) fun j => by simpa only [map_one, mul_one] using (aux_sym_4684 _).2 (c j) 1
    exact ⟨b, M, aux_sym_8407.tower_top, by rwa [algebraMap_smul]⟩
  · obtain ⟨c, c1, c2⟩ := (Fintype.not_linearIndependent_iff (R := A') (v := fun i (p : Fin pb.dim × Fin μ) =>
      (ψ (pb.basis.repr (x i) p.1) %ₘ ψ D).coeff p.2)).1 fun a => by simpa using a.fintype_card_le_finrank
    refine ⟨c, Function.ne_iff.2 c2, d3.trans ((aux_sym_3308 _).2 fun j => Polynomial.ext fun n => ?_)⟩
    by_cases l : n < μ
    · rw [map_sum, Finset.sum_apply', map_sum, ← Polynomial.modByMonicHom_apply, map_sum]
      simp only [aux_sym_5381, map_smul]
      simpa using congrFun c1 (j, ⟨n, l⟩)
    · exact Polynomial.coeff_eq_zero_of_degree_lt ((Polynomial.degree_modByMonic_lt _ aux_sym_1403).trans_le
        (Polynomial.degree_le_of_natDegree_le (by omega)))
end

section
variable {k σ : Type} [Field k] {R g a : ℕ}
theorem aux_sym_1860 (p : MvPolynomial σ k) : optionEquivLeft k σ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on <;> simp [*]
theorem up {p : Polynomial (MvPolynomial σ k)} (h1 : p.natDegree ≤ a) (h2 : ∀ i, (p.coeff i).totalDegree ≤ g) :
    ((optionEquivLeft k σ).symm p).totalDegree ≤ g + a := by
  rw [p.as_sum_range_C_mul_X_pow, map_sum]
  refine totalDegree_finsetSum_le fun i m => ?_
  rw [← aux_sym_1860, ← optionEquivLeft_X_none, ← map_pow, ← map_mul, AlgEquiv.symm_apply_apply]
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (h2 i)) ?_)
  rw [totalDegree_X_pow]
  exact (Nat.lt_succ_iff.1 (Finset.mem_range.1 m)).trans h1
theorem aux_sym_27 {S : Type} [CommRing S] [Nontrivial S] [Algebra (MvPolynomial σ k) S] (pb : PowerBasis (MvPolynomial σ k) S)
    (hq : ∀ i, ((minpoly (MvPolynomial σ k) pb.gen).coeff i).totalDegree ≤ R) {p : MvPolynomial (Option σ) k} (h : p.totalDegree ≤ g) (i) :
    (pb.basis.repr ((optionEquivLeft k σ p).aeval pb.gen) i).totalDegree ≤ g + g * R := by
  classical
  have aux_sym_9569 : ∀ j i, (pb.basis.repr (pb.gen ^ j) i).totalDegree ≤ j * R := fun j => by
    induction j with
    | zero =>
      intro i
      rw [show pb.gen ^ 0 = _ from (pb.basis_eq_pow ⟨0, pb.dim_pos⟩).symm, Module.Basis.repr_self_apply]
      split_ifs <;> simp
    | succ j ih =>
      intro i
      rw [pow_succ', ← Algebra.leftMulMatrix_mulVec_repr, pb.leftMulMatrix, pb.minpolyGen_eq, add_mul, one_mul, add_comm]
      refine totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans (add_le_add ?_ (ih l))
      simp only [of_apply]
      split_ifs <;> simp [hq]
  rw [Polynomial.aeval_eq_sum_range, map_sum, Finset.sum_apply']
  refine totalDegree_finsetSum_le fun j m => ?_
  rw [map_smul]
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans h) ((aux_sym_9569 j i).trans ?_))
  exact Nat.mul_le_mul_right _ ((Nat.lt_succ_iff.1 (Finset.mem_range.1 m)).trans ((natDegree_optionEquivLeft _ _).le.trans
    ((degreeOf_le_totalDegree _ _).trans h)))
theorem poly_coeff_le_of_finset_lem_8 {S ι : Type} [CommRing S] (s : Finset ι) (f : ι → Polynomial S) (d : ι → ℕ) (h : ∀ i, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧ (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨Polynomial.natDegree_mul_le_of_le (h i) ih.1, by rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (h i) ih.1, ih.2]⟩
theorem aux_sym_4519 [Infinite k] [Fintype σ] {D : MvPolynomial (Option σ) k} (h : D ≠ 0) : ∃ (ψ : MvPolynomial (Option σ) k ≃ₐ[k]
    Polynomial (MvPolynomial σ k)) (c : k), (ψ (C c * D)).Monic ∧ (ψ (C c * D)).natDegree ≤ D.totalDegree := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, eval c (homogeneousComponent D.totalDegree D * X none) ≠ 0 := by
    by_contra! n
    obtain ⟨μ, m1, aux_sym_1112⟩ := D.support.exists_mem_eq_sup (support_nonempty.2 h) fun μ => μ.sum fun _ e => e
    refine mul_ne_zero (fun z => mem_support_iff.1 m1 ?_) (X_ne_zero _) (MvPolynomial.funext fun c => (n c).trans (map_zero _).symm)
    have := congrArg (·.coeff μ) z
    beta_reduce at this
    rwa [coeff_homogeneousComponent, ite_eq_left (by exact aux_sym_1112.symm)] at this
  rw [map_mul, eval_X, mul_ne_zero_iff] at hc
  have c0 := hc.2
  let w : Option σ → MvPolynomial (Option σ) k := fun o => o.elim 0 fun j => X (some j)
  let φ := AlgEquiv.ofAlgHom (aeval fun o => C (c o) * X none + w o)
    (aeval fun o => C (o.elim 1 (fun j => -c (some j)) / c none) * X none + w o)
    (algHom_ext fun o => MvPolynomial.funext fun x => by cases o <;> simp [w] <;> field_simp; ring)
    (algHom_ext fun o => MvPolynomial.funext fun x => by cases o <;> simp [w] <;> field_simp; ring)
  let f : Option σ → Polynomial (MvPolynomial σ k) := fun o => Polynomial.C (C (c o)) * Polynomial.X + Polynomial.C (o.elim 0 X)
  have e : ∀ p, (φ.trans (optionEquivLeft k σ)) p = aeval f p := fun p => (comp_aeval_apply _ (optionEquivLeft k σ).toAlgHom p).trans
    (congrArg (aeval · p) (funext fun o => by cases o <;> simp [w, f]))
  have l := fun μ : Option σ →₀ ℕ => poly_coeff_le_of_finset_lem_8 μ.support (fun o => f o ^ μ o) μ fun o =>
    (Polynomial.natDegree_pow_le_of_le (μ o) Polynomial.natDegree_linear_le).trans (mul_one _).le
  have e1 : aeval f D = ∑ μ ∈ D.support, Polynomial.C (C (D.coeff μ)) * ∏ o ∈ μ.support, f o ^ μ o := eval₂_eq _ _ _
  have h1 : (aeval f D).natDegree ≤ D.totalDegree := e1 ▸ Polynomial.natDegree_sum_le_of_forall_le _ _ fun μ m =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((l μ).1.trans (le_totalDegree m))
  have h2 : (aeval f D).coeff D.totalDegree = C (eval c (homogeneousComponent D.totalDegree D)) := by
    rw [e1, Polynomial.finset_sum_coeff, homogeneousComponent_apply, Finset.sum_filter, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ m => ?_
    rw [Polynomial.coeff_C_mul]
    split_ifs with z
    · rw [← z, show (∏ o ∈ μ.support, f o ^ μ o).coeff μ.degree = _ from (l μ).2, eval_monomial, map_mul, Finsupp.prod, map_prod]
      refine congrArg _ (Finset.prod_congr rfl fun o _ => ?_)
      simpa [Polynomial.coeff_C] using Polynomial.coeff_pow_of_natDegree_le (m := μ o)
        (Polynomial.natDegree_linear_le (a := C (c o)) (b := o.elim 0 X))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((l μ).1.trans_lt (lt_of_le_of_ne (le_totalDegree m) z))]
      simp
  refine ⟨φ.trans (optionEquivLeft k σ), (eval c (homogeneousComponent D.totalDegree D))⁻¹, ?_⟩
  rw [e, map_mul, aeval_C, Polynomial.algebraMap_apply]
  have h3 := (Polynomial.natDegree_C_mul_le (algebraMap k _ (eval c (homogeneousComponent D.totalDegree D))⁻¹) _).trans h1
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ h3 (by
    rw [Polynomial.coeff_C_mul, h2, algebraMap_eq, ← C_mul, inv_mul_cancel₀ hc.1, C_1]), h3⟩
end

end aux_sym_4729.K.AuxStruct196
