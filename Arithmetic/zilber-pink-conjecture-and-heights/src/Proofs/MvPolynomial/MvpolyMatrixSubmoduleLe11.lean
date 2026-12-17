import Proofs.MvPolynomial.MvpolyPolyMatrix214
import Proofs.Matrix.MatrixLinearMapRingHomEq13
import Proofs.Matrix.MatrixLinearMapSubgroup2

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace aux_sym_6671.aux_sym_2962.MvpolyMatrixNs20
open Matrix Complex Filter Topology aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2962.Ab
open aux_sym_10665 (aux_sym_364)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)
open MvPolynomial (eval)
variable {D : AuxStruct54} {K : AuxStruct76 D} (cn : aux_sym_10665.auxDef_10560) (aux_sym_822 : aux_sym_7375) (aux_sym_7353 : mvpolyTraceRingHomDef) (it : auxDef_4442) (aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3) {k M N : ℕ} {f g f' g' : aux_sym_6710 D}
  {y : aux_sym_3583 D.n ℝ} {β γ δ : aux_sym_5527 D.n} {c : aux_sym_8668 D}

theorem aux_sym_10111 (d : M ∣ N) : D.aux_sym_5807 N ≤ D.aux_sym_5807 M := by
  exact Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem aux_lem_29820 : AuxNs231 D D.X := by
  exact fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem aux_eq_lem_9126 : aux_sym_120 D (aux_sym_4062 (aux_sym_5088 γ)) k f = aux_sym_10665.aux_sym_120 D γ k f := by
  rw [K.aux_eq_lem_1690, show aux_sym_4062 (aux_sym_5088 γ) = L.aux_sym_7426 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
theorem aux_sym_5381 (aux_sym_9982 : AuxStruct23.auxDef_13616) (D : AuxStruct54) (h : 0 < N) : ∃ Δ : Set (aux_sym_5527 D.n), Δ.Finite ∧ Δ ⊆ D.aux_sym_5807 3 ∧
    ∀ γ ∈ D.aux_sym_5807 3, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ D.aux_sym_5807 N := by
  exact K.aux_lem_184 fun z => ((aux_sym_9982 D).1 N h).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right (aux_sym_10111 (one_dvd 3)) z)
theorem aux_lem_32450 (h : 0 < N) : Finite {M // 3 ∣ M ∧ M ∣ N} := by
  exact ((Set.finite_Iic N).subset (t := {M | 3 ∣ M ∧ M ∣ N}) fun _ m => Nat.le_of_dvd h m.2).to_subtype

section
include cn
theorem aux_lem_12434 (m : D.AuxStruct153 M k f) (h : γ ∈ D.aux_sym_5807 M) (hy : y ∈ D.X) : aux_sym_10665.aux_sym_120 D γ k f y = f y := by
  exact (congrArg (· / _) (m.2 γ h y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k (aux_sym_8275 cn (aux_lem_7335 h) hy).1))
theorem aux_eq_lem_411 (m : D.AuxStruct153 M k f) (h : δ ∈ D.aux_sym_5807 3) (e : γ * δ⁻¹ ∈ D.aux_sym_5807 M) (hy : y ∈ D.X) :
    aux_sym_10665.aux_sym_120 D δ k f y = aux_sym_10665.aux_sym_120 D γ k f y := by
  rw [← inv_mul_cancel_right γ δ, ← aux_sym_7718 cn h hy]
  exact congrArg (· / _) (aux_lem_12434 cn m e (aux_sym_9938 (aux_lem_7335 h) hy)).symm
include aux_sym_6198 in
theorem aux_sym_332 (aux_sym_9982 : AuxStruct23.auxDef_13616) (h0 : 0 < M) (m : D.AuxStruct153 M k f) (h : β ∈ D.aux_sym_5807 3) : aux_sym_9784 D k (aux_sym_10665.aux_sym_120 D β k f) ∧ aux_sym_9784 D k f := by
  obtain ⟨Δ, a, b, e⟩ := aux_sym_5381 aux_sym_9982 D h0
  have : (fun γ (y : D.X) => aux_sym_10665.aux_sym_120 D γ k f y) '' D.aux_sym_5807 3 ⊆ (fun γ (y : D.X) => aux_sym_10665.aux_sym_120 D γ k f y) '' Δ := by
    rintro _ ⟨γ, p, rfl⟩
    exact (e γ p).imp fun δ q => ⟨q.1, funext fun y => aux_eq_lem_411 cn m (b q.1) q.2 y.2⟩
  refine ⟨⟨((aux_sym_6198 D).2.2 β k f (aux_lem_7335 h)).1 m.1, ((a.image _).subset this).subset ?_⟩, m.1, (a.image _).subset this⟩
  rintro _ ⟨γ, p, rfl⟩
  exact ⟨β * γ, mul_mem h p, funext fun y => (aux_sym_7718 cn p y.2).symm⟩
theorem of_subgroup_lem_27 (d : 3 ∣ M) {S : Set (aux_sym_5527 D.n)} (s : D.aux_sym_5807 M ≤ Subgroup.closure (S ∩ D.aux_sym_5807 M)) (m : f ∈ D.aux_sym_4913)
    (h : ∀ γ ∈ S, γ ∈ D.aux_sym_5807 M → ∀ y ∈ D.X, aux_sym_10665.aux_sym_120 D γ k f y = f y) : D.AuxStruct153 M k f := by
  have : ∀ γ ∈ Subgroup.closure (S ∩ D.aux_sym_5807 M), γ ∈ D.aux_sym_5807 3 ∧ ∀ y ∈ D.X, aux_sym_10665.aux_sym_120 D γ k f y = f y := fun γ p => by
    induction p using Subgroup.closure_induction with
    | mem γ p => exact ⟨aux_sym_10111 d p.2, h γ p.1 p.2⟩
    | one => exact ⟨one_mem _, fun y hy => by
        rw [aux_sym_10665.aux_sym_120, aux_sym_324, show aux_sym_364 D 1 = 1 from L.aux_eq_lem_9070, aux_eq_lem_13875 cn hy, one_pow, div_one]⟩
    | mul γ δ _ _ a b => exact ⟨mul_mem a.1 b.1, fun y hy => (aux_sym_7718 cn b.1 hy).symm.trans
        ((congrArg (· / _) (a.2 _ (aux_sym_9938 (aux_lem_7335 b.1) hy))).trans (b.2 y hy))⟩
    | inv γ _ a => exact ⟨inv_mem a.1, fun y hy => (congrArg (· / _) (a.2 _ (aux_sym_9938 (aux_lem_7335 (inv_mem a.1)) hy)).symm).trans
        (aux_eq_lem_14531 cn a.1 hy)⟩
  exact ⟨m, fun γ p y hy => ((div_eq_iff (pow_ne_zero k (aux_sym_8275 cn (aux_lem_7335 p) hy).1)).1 ((this γ (s p)).2 y hy)).trans
    (mul_comm _ _)⟩
end

include aux_sym_7353
theorem aux_lem_11087 (h : K.J c k f f') (a : ∀ x ∈ D.X, f x = g x) (b : ∀ x ∈ D.X, f' x = g' x) : K.J c k g g' := by
  exact (nhds_iff_lem K aux_sym_7353 ((((aux_sym_7353 D K c).2.2.2.1 _ _ _ h).2.2.2.1 g').2 (eventually_mem_nhdsWithin.mono b))).2
    (eventually_mem_nhdsWithin.mono a)
theorem of_complex_lem_678 (h : K.J c k f f') (a : ℂ) : K.J c k (a • f) (c.σ a • f') := by
  have := (((aux_sym_7353 D K c).2.2.2.1 _ _ _ h).2.2.2.2 _ _ _ (a - 1) h).2 rfl
  rwa [map_sub, map_one, sub_smul, sub_smul, one_smul, one_smul, sub_add_cancel, sub_add_cancel] at this
theorem of_complex_lem_712 {κ : Type} {θ θ' : aux_sym_3583 D.n ℝ → κ → ℂ} (h : K.aux_sym_733 c k θ θ') : aux_sym_5591 (θ' c.y') (c.σ ∘ θ c.y) := by
  exact ⟨_, pow_ne_zero k c.ok.2.2.2.1, funext fun i => ((aux_sym_7353 D K c).2.2.2.1 _ _ _ (h i)).2.2.1⟩
include it in
theorem aux_sym_407 {r j : ℕ} {θ θ' : aux_sym_3583 D.n ℝ → Fin r → ℂ} (B : AuxStruct50 M k θ) (h : K.aux_sym_733 c k θ θ') {P : MvPolynomial (Fin r) ℂ}
    (p : P.IsHomogeneous j) (z : ∀ x ∈ D.X, eval (θ' x) (P.map (c.σ : ℂ →+* ℂ)) = 0) : ∀ x ∈ D.X, eval (θ x) P = 0 := by
  obtain ⟨⟨_, B, -⟩, -⟩ := B
  obtain ⟨_, -, u⟩ := B.full
  have a := (aux_sym_7353 D K c).2.2.2.2.1 _ _ _ _ _ P h p
  exact (it D _).2.2 0 _ aux_lem_29820 isPreconnected_connectedComponentIn (fun x m => ⟨(it D _).1.1 ((u j _).2
    ⟨P, p, fun _ _ => rfl⟩).1.1 x m, 0, analyticAt_const, .of_forall fun _ => rfl⟩) _ c.ok.1 ((nhds_iff_lem K aux_sym_7353 a).1
      (aux_lem_11087 aux_sym_7353 (of_complex_lem_678 aux_sym_7353 a 0) (fun _ _ => zero_mul _) fun x m => by simp [z x m]))
include cn it in
theorem aux_sym_5205 {r : ℕ} {η : aux_sym_3583 D.n ℝ → Fin r → ℂ} (d : 3 ∣ M) (B : AuxStruct50 M k η) (R : mvpolyMatrixRingHomDef_13 η) {S : Set (aux_sym_5527 D.n)}
    (s : D.aux_sym_5807 M ≤ Subgroup.closure (S ∩ D.aux_sym_5807 M)) : ∃ Q : Set (aux_sym_3583 D.n ℝ), Q.Finite ∧ (∀ q ∈ Q, D.aux_sym_3590 q) ∧
    ∀ (σ : ℂ ≃+* ℂ) (η' : aux_sym_3583 D.n ℝ → Fin r → ℂ), (∀ i, (η' · i) ∈ D.aux_sym_4913) → (∀ x ∈ D.X,
      (∃ c : aux_sym_8668 D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ K.aux_sym_733 c k η η') ∧ ∃ c : aux_sym_8668 D, c.y' = x ∧ K.aux_sym_733 c k η η' ∧
        ∀ γ ∈ S, ∀ i, K.J c k (aux_sym_10665.aux_sym_120 D γ k (η · i)) (aux_sym_10665.aux_sym_120 D γ k (η' · i))) → ∃ t : ℂ, t ≠ 0 ∧ ∀ x ∈ D.X, η' x = t • η x := by
  obtain ⟨Q, aux_sym_1323, aux_sym_1492, R⟩ := R
  refine ⟨Q, aux_sym_1323, aux_sym_1492, fun σ η' m h => ?_⟩
  choose A hA using fun i => show ∃ a : Fin r → ℂ, ∀ x ∈ D.X, η' x i = a ⬝ᵥ η x by
    obtain ⟨P, p, e⟩ := B.2.2.2.2 1 (η' · i) ((mul_one k).symm ▸ of_subgroup_lem_27 cn d s (m i) fun γ a b x hx => by
      obtain ⟨c, rfl, u, v⟩ := (h x hx).2
      exact (((((aux_sym_7353 D K c).2.2.2.1 _ _ _ (u i)).2.2.2.1 _).1 (aux_lem_11087 aux_sym_7353 (v γ a i) (fun _ => aux_lem_12434 cn (B.2.2.1 i) b)
        fun _ _ => rfl)).eq_of_nhdsWithin hx).symm)
    rw [← MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.homogeneousSubmodule_one_eq_span_X,
      Submodule.mem_span_range_iff_exists_fun] at p
    obtain ⟨a, rfl⟩ := p
    exact ⟨a, fun x hx => (e x hx).trans (by simp [dotProduct])⟩
  have e : ∀ x ∈ D.X, of A *ᵥ η x = η' x := fun x hx => funext fun i => (hA i x hx).symm
  obtain ⟨t, t0, ht⟩ := R σ (of A) (fun x hx => by
    obtain ⟨c, rfl, rfl, u, v⟩ := (h x hx).1
    exact ⟨c.y, c.ok.1, (e _ hx).symm ▸ of_complex_lem_712 aux_sym_7353 v, u⟩) fun j P p => ⟨fun z x hx => by
      obtain ⟨c, rfl, rfl, -, v⟩ := (h x hx).1
      have := ((aux_sym_7353 D K c).2.2.2.1 _ _ _ ((aux_sym_7353 D K c).2.2.2.2.1 _ _ _ _ _ P v p)).2.2.1
      simp only [z _ c.ok.1, map_zero] at this
      rw [e _ hx]
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ c.ok.2.2.2.1), fun z => by
      obtain ⟨c, rfl, -, -, v⟩ := (h _ aux_sym_4150).1
      exact aux_sym_407 aux_sym_7353 it B v p fun x hx => e x hx ▸ z x hx⟩
  exact ⟨t, t0, fun x hx => by rw [← e x hx, ht, smul_mulVec, one_mulVec]⟩

include cn it aux_sym_6198 in
theorem aux_sym_4533 (aux_sym_9982 : AuxStruct23.auxDef_13616) (fg : AuxNs317) (el : nhdsNormExpDef) (ex : eventuallyDef_22) : auxDef_8347 := by
  intro D K Y N h0
  have h3 : 0 < 3 * N := by positivity
  obtain ⟨Δ, d1, d2, d3⟩ := aux_sym_5381 aux_sym_9982 D h3
  obtain ⟨S, s1, s2⟩ := (Subgroup.fg_iff _).1 (fg D _ h3)
  have aux_sym_7098 : S ⊆ D.aux_sym_5807 (3 * N) := s1 ▸ Subgroup.subset_closure
  have := aux_lem_32450 h3
  let ι := {M // 3 ∣ M ∧ M ∣ 3 * N}
  have := Fintype.ofFinite ι
  have b := fun M : ι => Y.bs M (Nat.pos_of_dvd_of_pos M.2.2 h3) M.2.1
  choose j hj using fun M => (b M).1
  choose Q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun M : ι => aux_sym_5205 (K := K) cn aux_sym_7353 it M.2.1 (b M).2.1 (b M).2.2 (S := S ∪ Δ) fun γ p => by
    obtain ⟨δ, u, v⟩ := d3 γ (aux_sym_10111 M.2.1 p)
    rw [← inv_mul_cancel_right γ δ]
    exact mul_mem (Subgroup.closure_mono (Set.subset_inter Set.subset_union_left fun a q => aux_sym_10111 M.2.2 (aux_sym_7098 q)) (s1.ge v))
      (Subgroup.subset_closure ⟨.inr u, inv_mem_iff.1 ((mul_mem_cancel_left p).1 (aux_sym_10111 M.2.2 v))⟩)
  let o : ι := ⟨3, dvd_rfl, dvd_mul_right _ _⟩
  refine (ex D K _ _ _ (b o).2.1 (Σ M : ι, Fin (Y.r M)) (fun a => j a.1) (fun a x => Y.η a.1 x a.2) (aux_sym_5088 '' (S ∪ Δ)) _
    (fun a => hj a.1 ▸ (aux_sym_332 cn aux_sym_6198 aux_sym_9982 (Nat.pos_of_dvd_of_pos a.1.2.2 h3) ((b a.1).2.1.2.2.1 a.2) (one_mem _)).2)
    ((s2.union d1).image _) (Set.forall_mem_image.2 fun γ p => (el D).2.2.1 γ (p.elim (fun p => aux_sym_10111 o.2.2 (aux_sym_7098 p)) (d2 ·)))
    (Set.finite_iUnion aux_sym_1323) fun q p => (Set.mem_iUnion.1 p).elim fun M => aux_sym_1492 M q).mono fun σ ⟨θ', f', _, m, h⟩ x hx => ?_
  have e : ∀ (d : aux_sym_8668 D) γ, Eqv K (Y.w 3) (Y.η 3) d θ' (fun a : Σ M : ι, Fin (Y.r M) => j a.1) (fun a x => Y.η a.1 x a.2) f'
      (aux_sym_5088 γ) → ∀ (M : ι) i, K.J d (Y.w M) (aux_sym_10665.aux_sym_120 D γ (Y.w M) (Y.η M · i)) (aux_sym_10665.aux_sym_120 D γ (Y.w M) (f' ⟨M, i⟩)) :=
    fun d γ a M i => by rw [← aux_eq_lem_9126, ← aux_eq_lem_9126, hj M]; exact a.2 ⟨M, i⟩
  choose t t0 ht using fun M : ι => aux_sym_4257 M σ (fun x i => f' ⟨M, i⟩ x) (fun i => m _) fun x hx => by
    obtain ⟨⟨c, u, v, w⟩, d, u', v', w'⟩ := h x hx
    exact ⟨⟨c, u.1, u.2.1, fun q => v (Set.mem_iUnion.2 ⟨M, q⟩), fun i => hj M ▸ w ⟨M, i⟩⟩, d, u'.2.1,
      fun i => hj M ▸ v' ⟨M, i⟩, fun γ p => e d γ (w' _ ⟨γ, p, rfl⟩) M⟩
  obtain ⟨d, u, -, w⟩ := (h x hx).2
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (t o) (b o).2.1.2.1
  have h_step_23458 : τ ≠ 0 := fun z => t0 o (by rw [← hτ, z, zero_pow (b o).2.1.2.1.ne'])
  obtain ⟨c, c1, -, c2, -, -, aux_sym_10146⟩ := (aux_sym_7353 D K d).2.2.2.2.2.1 τ h_step_23458
  have a : ∀ M : ι, ∀ γ ∈ D.aux_sym_5807 3, ∀ i, K.J c (Y.w M) (aux_sym_10665.aux_sym_120 D γ (Y.w M) (Y.η M · i))
      ((t M / τ ^ Y.w M) • aux_sym_10665.aux_sym_120 D γ (Y.w M) (Y.η M · i)) := fun M γ p i => by
    obtain ⟨δ, q, q'⟩ := d3 γ p
    have r := fun x => aux_eq_lem_411 cn ((b M).2.1.2.2.1 i) (d2 q) (aux_sym_10111 M.2.2 q') (y := x)
    rw [aux_sym_10146, smul_smul, mul_div_cancel₀ _ (pow_ne_zero _ h_step_23458)]
    refine aux_lem_11087 aux_sym_7353 (e d δ (w _ ⟨δ, .inr q, rfl⟩) M i) r fun x m => ?_
    rw [Pi.smul_apply, ← r x m]
    exact (congrArg (· / _) (congrFun (ht M _ (aux_sym_9938 (aux_lem_7335 (d2 q)) m)) i)).trans (mul_div_assoc _ _ _)
  refine ⟨c, c1.trans u.1, c2.trans u.2.1, fun i => ?_, fun M p q => ⟨_, div_ne_zero (t0 ⟨M, p, q.mul_left 3⟩)
    (pow_ne_zero _ h_step_23458), a ⟨M, p, q.mul_left 3⟩⟩⟩
  have r := fun x => aux_lem_12434 cn ((b o).2.1.2.2.1 i) (one_mem _) (y := x)
  exact aux_lem_11087 aux_sym_7353 (a o 1 (one_mem _) i) r fun x m => by rw [hτ, div_self (t0 o), one_smul]; exact r x m

include aux_sym_822 in
theorem aux_sym_8472 (c : aux_sym_8668 D) (h : β ∈ D.aux_sym_5807 3) (hy : y ∈ D.X) : ∃ m : aux_sym_8668 D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = aux_sym_47 β y ∧
    ∀ k f, complexEventuallyNhdsDef_25 D f (aux_sym_47 β y) → K.J m k (aux_sym_10665.aux_sym_120 D β k f) f := by
  have a := aux_eq_lem_10405 (aux_lem_7335 h)
  obtain ⟨t, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739⟩ := (aux_sym_7353 D K c).2.2.2.2.2.2.2.2.2 _ a.1 _ hy _ (a.2.2 _ hy)
  refine ⟨t, t1, t2, aux_sym_9222, fun k f o => (((aux_sym_7353 D K t).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨aux_sym_9222 ▸ o,
    eventually_mem_nhdsWithin.mono fun x hx => ?_⟩⟩
  rw [aux_sym_9739, one_pow, one_smul, aux_sym_8421, aux_decl_659, aux_eq_lem_2265 K aux_sym_822 h hx]
  rfl
include cn aux_sym_822 it aux_sym_6198 in
theorem aux_decl_350 {Y : aux_sym_9860 D} {σ : ℂ ≃+* ℂ} (h0 : 0 < N) (h : ∀ x ∈ D.X, ∃ c : aux_sym_8668 D, c.σ = σ ∧ c.y' = x ∧ AuxStruct77 K Y N c) :
    aux_sym_953 σ (AuxStruct77 K Y N) := by
  refine fun y hy => ⟨?_, h y hy⟩
  have B := (Y.bs 3 three_pos dvd_rfl).2.1
  obtain ⟨𝒯, b, -⟩ := B.1
  obtain ⟨x, hx, s, s0, e⟩ := b.model.image (σ ∘ Y.η 3 y) (fun z => b.model.ne y hy (funext fun i =>
    (map_eq_zero σ).1 (congrFun z i))) ((b.model.aux_sym_4076 y hy).imp fun T p => ⟨p.1, fun z => p.2 ((map_eq_zero σ).1
      ((map_prod σ _ _).trans z))⟩) fun j P p z => by
    obtain ⟨c, rfl, -, u, -⟩ := h y hy
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (c.σ : ℂ →+* ℂ) c.σ.surjective P
    have := congrArg (c.σ : ℂ →+* ℂ) (aux_sym_407 aux_sym_7353 it B u (p.of_map c.σ.injective) z y hy)
    rwa [MvPolynomial.map_eval, map_zero] at this
  obtain ⟨c, rfl, rfl, u, v⟩ := h x hx
  obtain ⟨s', s1, e'⟩ := of_complex_lem_712 aux_sym_7353 u
  obtain ⟨β, p, rfl⟩ := (b.sep _ c.ok.1 _ hy).1 ⟨c.σ.symm (s / s'), (map_ne_zero _).2 (div_ne_zero s0 s1), funext fun i =>
    c.σ.injective ((congrFun e i).trans (by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, c.σ.apply_symm_apply,
        show c.σ _ = s' * _ from congrFun e' i, ← mul_assoc, div_mul_cancel₀ _ s1]))⟩
  obtain ⟨m, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := aux_sym_8472 (K := K) aux_sym_822 aux_sym_7353 c p c.ok.1
  obtain ⟨n, n1, aux_sym_6544, -, aux_sym_9071⟩ := aux_sym_8472 (K := K) aux_sym_822 aux_sym_7353 c p hx
  obtain ⟨l, l1, aux_sym_1247, aux_sym_2187, -, -, aux_sym_3490⟩ := (aux_sym_7353 D K m).2.2.2.2.2.2.1
  obtain ⟨d, d1, d2, d3, -, -, -, aux_sym_5663⟩ := (aux_sym_7353 D K l).2.2.2.2.2.2.2.1 c (aux_sym_2187.trans aux_sym_1112).symm
  obtain ⟨a, a1, a2, -, -, -, -, aux_sym_6438⟩ := (aux_sym_7353 D K d).2.2.2.2.2.2.2.1 n (aux_sym_6544.trans d3.symm)
  have w : ∀ k (t : ℂ), ∀ f ∈ D.aux_sym_4913, K.J c k (aux_sym_10665.aux_sym_120 D β k f) (t • aux_sym_10665.aux_sym_120 D β k f) → K.J a k f (t • f) := fun k t f o j => by
    have := of_complex_lem_678 aux_sym_7353 (aux_sym_9071 k f ((it D f).1.1 o.1 _ (aux_sym_9938 (aux_lem_7335 p) hx))) t
    rw [n1] at this
    exact aux_sym_6438 _ _ _ _ (aux_sym_5663 _ _ _ _ ((aux_sym_3490 _ _ _).1 (aux_sym_3185 k f ((it D f).1.1 o.1 _ hy))) j) this
  refine ⟨a, by rw [a1, d1, l1, m1, n1]; rfl, a2.trans (d2.trans (aux_sym_1247.trans aux_sym_9946)), fun i => ?_, fun M q q' => (v M q q').imp
    fun t z => ⟨z.1, fun γ o i => w _ _ _ (((aux_sym_6198 D).2.2 γ _ _ (aux_lem_7335 o)).1 ((Y.bs M (Nat.pos_of_dvd_of_pos q' h0) q).2.1.2.2.1
      i).1) (aux_lem_11087 aux_sym_7353 (z.2 _ (mul_mem o p) i) (fun x m => (aux_sym_7718 cn p m).symm) fun x m => congrArg (t * ·) (aux_sym_7718 cn p m).symm)⟩⟩
  have r := fun x m => (aux_lem_12434 cn (B.2.2.1 i) p (y := x) m).symm
  simpa only [one_smul] using w _ 1 _ (B.2.2.1 i).1 (aux_lem_11087 aux_sym_7353 (u i) r fun x m => (r x m).trans (one_mul _).symm)
include cn it aux_sym_6198 in
theorem aux_sym_6943 (aux_sym_9982 : AuxStruct23.auxDef_13616) (aux_sym_4960 : auxDef_11178) (pf : aux_sym_7729) (aux_sym_3724 : auxDef_11151) (sp : auxDef_11956) (aux_sym_4565 : auxDef_10205) (aux_sym_3452 : matrixNhdsIUnionDef) (Y : aux_sym_9860 D) (h0 : 0 < N) :
    ∃ b : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, σ z = z) → ∀ x ∈ D.X, ∃ c : aux_sym_8668 D, c.σ = σ ∧ c.y' = x ∧ AuxStruct77 K Y N c := by
  classical
  have B := (Y.bs 3 three_pos dvd_rfl).2.1
  obtain ⟨Δ, d1, d2, d3⟩ := aux_sym_5381 aux_sym_9982 D h0
  obtain ⟨⟨𝒢, g1, g2, aux_sym_8244⟩, -⟩ := aux_sym_4960 D K _ _ _ B
  have := aux_lem_32450 h0
  have := d1.to_subtype
  have := g1.fintype
  let ι := Σ M : {M // 3 ∣ M ∧ M ∣ N}, Fin (Y.r M) × Δ
  have := Fintype.ofFinite ι
  have b := fun M : {M // 3 ∣ M ∧ M ∣ N} => Y.bs M (Nat.pos_of_dvd_of_pos M.2.2 h0) M.2.1
  choose j hj using fun M => (b M).1
  have r : ∀ a : ι, aux_sym_9784 D (Y.w 3 * j a.1) (aux_sym_10665.aux_sym_120 D a.2.2 (Y.w a.1) (Y.η a.1 · a.2.1)) := fun a =>
    hj a.1 ▸ (aux_sym_332 cn aux_sym_6198 aux_sym_9982 (Nat.pos_of_dvd_of_pos a.1.2.2 h0) ((b a.1).2.1.2.2.1 _) (d2 a.2.2.2)).1
  have P := pf D K _ _ _ B _ aux_sym_4150
  choose aux_sym_8407 h1 using fun i => (aux_sym_3724 D K _ _ _ aux_sym_4150 ((P 1).1 (Y.η 3 · i) (by
    rw [mul_one]; exact (aux_sym_332 cn aux_sym_6198 aux_sym_9982 three_pos (B.2.2.1 i) (one_mem _)).2))).2.1
  choose aux_sym_6691 h2 using fun a : 𝒢 × Fin D.n × Fin D.n => (aux_sym_3724 D K _ _ _ aux_sym_4150 ((P _).2 _ (g2 _ a.1.2) a.2.1 a.2.2)).2.1
  choose aux_sym_5404 h3 using fun a => (aux_sym_3724 D K _ _ _ aux_sym_4150 ((P _).1 _ (r a))).2.1
  refine ⟨Finset.univ.biUnion aux_sym_8407 ∪ Finset.univ.biUnion aux_sym_6691 ∪ Finset.univ.biUnion aux_sym_5404 ∪
    Finset.univ.image fun a : Fin D.n × Fin D.n => D.aux_sym_68 D.y₀ a.1 a.2, fun σ h x hx => ?_⟩
  simp only [Finset.forall_mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.forall_mem_image,
    forall_exists_index, forall_true_left] at h
  obtain ⟨⟨⟨aux_sym_5336, aux_sym_5555⟩, aux_sym_3657⟩, aux_sym_9236⟩ := h
  let c : aux_sym_8668 D := ⟨σ, _, _, 1, 1, aux_sym_4150, aux_sym_4150, ⟨by simp, by simp⟩, one_ne_zero, by
    rw [show (D.aux_sym_68 D.y₀).map σ = D.aux_sym_68 D.y₀ from Matrix.ext fun i j => @aux_sym_9236 (i, j), mul_one, one_mul, aux_sym_298.aux_sym_9507.aux_eq_lem_1629 D.mem]⟩
  have u : K.aux_sym_733 c (Y.w 3) (Y.η 3) (Y.η 3) := fun i => by
    simpa only [mul_one] using h1 i c rfl rfl rfl rfl fun z => aux_sym_5336 z i
  obtain ⟨f', v, w⟩ := aux_sym_4565 D K _ _ _ B c _ _ ι _ _ aux_lem_29820 (aux_sym_3452 D _ aux_sym_4150).2.1 (fun x hx => by
    obtain ⟨G, p, q⟩ := aux_sym_8244 x hx
    obtain ⟨𝒯, t, -⟩ := B.1
    obtain ⟨s1, s2⟩ := sp D K _ _ _ B c _ _ _ G.2 _ (g2 G p) u (fun i l => h2 (⟨G, p⟩, i, l) c rfl rfl rfl rfl fun z => aux_sym_5555 z _)
      aux_lem_29820 isPreconnected_connectedComponentIn aux_sym_4150 (fun y hy => ⟨fun i => (it D _).1.1 (t.aux_sym_5811 i).1 y hy,
        fun i l => (it D _).1.1 ((g2 G p).1 i l).1 y hy⟩) x hx
    obtain ⟨y, hy, e⟩ := s1 𝒯 t (t.model.aux_sym_4076 x hx) (t.model.ne x hx)
    exact (s2 y hy q e).imp fun d z => ⟨z.1, z.2.2.1, z.2.2.2.1⟩) aux_sym_4150 u r
  obtain ⟨d, a, a'⟩ := w x hx
  refine ⟨d, a.1, a.2.1, a.2.2, fun M p q => ⟨1, one_ne_zero, fun γ o i => ?_⟩⟩
  obtain ⟨δ, s, s'⟩ := d3 γ o
  have z := fun x => aux_eq_lem_411 cn ((b ⟨M, p, q⟩).2.1.2.2.1 i) (d2 s) (aux_sym_10111 q s') (y := x)
  have e := (it D _).2.2 _ _ aux_lem_29820 isPreconnected_connectedComponentIn (fun y hy => ⟨(w y hy).elim fun d z => z.1.2.1 ▸
    ((aux_sym_7353 D K d).2.2.2.1 _ _ _ (z.2 _)).2.1, (it D _).1.1 (r _).1.1 y hy⟩) _ aux_sym_4150 ((((aux_sym_7353 D K c).2.2.2.1 _ _ _
      (v ⟨⟨M, p, q⟩, i, δ, s⟩)).2.2.2.1 _).1 (h3 _ c rfl rfl rfl rfl fun z => aux_sym_3657 z _))
  have := aux_lem_11087 aux_sym_7353 (a' ⟨⟨M, p, q⟩, i, δ, s⟩) z fun x m => (e m).trans (z x m)
  rw [one_smul]
  exact hj ⟨M, p, q⟩ ▸ this
include cn aux_sym_822 it aux_sym_6198 in
theorem aux_sym_2903 (aux_sym_9982 : AuxStruct23.auxDef_13616) (aux_sym_4960 : auxDef_11178) (pf : aux_sym_7729) (aux_sym_3724 : auxDef_11151) (sp : auxDef_11956) (aux_sym_4565 : auxDef_10205) (aux_sym_3452 : matrixNhdsIUnionDef) (aux_sym_8744 : auxDef_14198) (aux_sym_10648 : auxDef_8347) : ringHomComplexDef_53 := by
  intro D K Y N h0
  obtain ⟨b, hb⟩ := aux_sym_6943 (K := K) cn aux_sym_7353 it aux_sym_6198 aux_sym_9982 aux_sym_4960 pf aux_sym_3724 sp aux_sym_4565 aux_sym_3452 Y h0
  have T := fun σ => aux_decl_350 (K := K) (Y := Y) (σ := σ) cn aux_sym_822 aux_sym_7353 it aux_sym_6198 h0
  exact aux_sym_8744
    { carrier := {σ | aux_sym_953 σ (AuxStruct77 K Y N)}
      one_mem' := T _ (hb _ fun _ _ => rfl)
      mul_mem' := fun p q => T _ fun x hx => by
        obtain ⟨d, rfl, rfl, u, v⟩ := (p x hx).2
        obtain ⟨c, rfl, e, u', v'⟩ := (q _ d.ok.1).2
        obtain ⟨a, a1, -, a2, -, -, -, a3⟩ := (aux_sym_7353 D K c).2.2.2.2.2.2.2.1 d e.symm
        refine ⟨a, a1, a2, fun i => a3 _ _ _ _ (u' i) (u i), fun M m m' => ?_⟩
        obtain ⟨t, t0, w⟩ := v M m m'
        obtain ⟨s, s0, w'⟩ := v' M m m'
        exact ⟨_, mul_ne_zero ((map_ne_zero d.σ).2 s0) t0, fun γ o i => by
          rw [← smul_smul]; exact a3 _ _ _ _ (w' γ o i) (of_complex_lem_678 aux_sym_7353 (w γ o i) s)⟩
      inv_mem' := fun p => T _ fun x hx => by
        obtain ⟨c, rfl, rfl, u, v⟩ := (p x hx).1
        obtain ⟨a, a1, -, a2, -, -, a3⟩ := (aux_sym_7353 D K c).2.2.2.2.2.2.1
        refine ⟨a, a1, a2, fun i => (a3 _ _ _).1 (u i), fun M m m' => (v M m m').elim fun t w =>
          ⟨_, (map_ne_zero a.σ).2 (inv_ne_zero w.1), fun γ o i => ?_⟩⟩
        simpa only [inv_smul_smul₀ w.1] using of_complex_lem_678 aux_sym_7353 ((a3 _ _ _).1 (w.2 γ o i)) t⁻¹ }
    b (fun σ h => T σ (hb σ h)) ((aux_sym_10648 D K Y N h0).mono T)

omit aux_sym_7353
theorem all : True ∧ True := (fun _ _ => ⟨trivial, trivial⟩) @aux_sym_4533 @aux_sym_2903
end aux_sym_6671.aux_sym_2962.MvpolyMatrixNs20
