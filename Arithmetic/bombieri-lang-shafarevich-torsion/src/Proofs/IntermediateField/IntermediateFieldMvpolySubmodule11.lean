import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEq4
set_option autoImplicit false

namespace AuxNs5267.AuxNs223
open MvPolynomial IntermediateField Filter aux_sym_10583 AuxNs
noncomputable section
variable {σ : AuxStruct286}

theorem aux_lem_24213 {D : AuxStruct249 σ} (c : D.aux_sym_3136) (j) : X j ∉ D.I := fun h => X_ne_zero j (c.1 _ h (isHomogeneous_X _ j))
theorem eval_ne_zero_lem_22 {D : AuxStruct249 σ} (c : D.aux_sym_3136) (j) {G : AuxStruct153 D.M σ.Q} {e : ℕ} (g : G.IsHomogeneous e) (n : G ∉ D.I) :
    ∃ x ∈ D.P, x j = 1 ∧ eval x G ≠ 0 := by
  obtain ⟨x, hx, z⟩ := D.dense _ _ (g.mul (isHomogeneous_X _ j)) fun m => (D.prime.mem_or_mem m).elim n (aux_lem_24213 c j)
  rw [map_mul, eval_X, mul_ne_zero_iff] at z
  exact ⟨_, (aux_eq_lem_14926 _ hx z.2).1, (aux_eq_lem_14926 _ hx z.2).2, (aeval_eq_lem_165 g _ x).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero z.2)) z.1)⟩
theorem aux_lt_lem_991 (D : AuxStruct249 σ) (c : D.aux_sym_3136) (n : ℕ) :
    ∃ D' : AuxStruct249 σ, D'.aux_sym_3136 ∧ D'.M = D.M ∧ ∀ j : Fin (D'.M + 1), j.1 < n → Pi.single j 1 ∈ D'.P := by
  induction n with
  | zero => exact ⟨D, c, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨D', c, m, ih⟩ := ih
    by_cases l : n < D'.M + 1
    swap
    · exact ⟨D', c, m, fun j _ => ih j (by omega)⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin (D'.M + 1), j.1 = n := ⟨⟨n, l⟩, rfl⟩
    obtain ⟨p, hp, p1, -⟩ := eval_ne_zero_lem_22 c j (isHomogeneous_X _ j) (aux_lem_24213 c j)
    obtain ⟨s, hs⟩ : ∃ s : (Fin (D'.M + 1) → σ.Q) → Fin (D'.M + 1) → AuxStruct153 D'.M σ.Q, ∀ v l, s v l = X l + C (v l) * X j := ⟨_, fun _ _ => rfl⟩
    have s1 : ∀ v l, (s v l).IsHomogeneous 1 := fun v l => hs v l ▸ (isHomogeneous_X _ l).add ((isHomogeneous_X _ j).C_mul _)
    have s2 : ∀ v l, v j = 0 → bind₁ (s (-v)) (s v l) = X l := fun v l e => by simp [hs, e]
    have aux_sym_7098 : ∀ (v x : Fin (D'.M + 1) → σ.Q) l, AuxNs283 (s v) x l = x l + v l * x j := fun v x l => by simp [AuxNs283, hs]
    obtain ⟨v, aux_sym_6589⟩ : ∃ v, v = Function.update p j 0 := ⟨_, rfl⟩
    have v0 : v j = 0 := by simp [aux_sym_6589]
    have r : ∀ l, aux_sym_9152 (v l) := fun l => by
      rw [aux_sym_6589, Function.update_apply]
      split_ifs
      exacts [by simpa using aux_lem_30833 0, hp.2.2.1 l]
    obtain ⟨h, a, -⟩ := aux_sym_378 D' (s v) (s (-v)) (s1 _) (s1 _) (fun l => s2 v l v0) (fun l => by simpa using s2 (-v) l (by simp [v0]))
      (fun x k l => aux_sym_7098 v x l ▸ aux_lem_14189 (k l) (aux_lem_16807 (r l) (k j))) fun x k l => aux_sym_7098 (-v) x l ▸ aux_lem_14189 (k l) (aux_lem_16807 (aux_lem_12570 (r l)) (k j))
    refine ⟨h.aux_sym_10990, h.aux_sym_7045 c, m, fun (i : Fin (D'.M + 1)) hi => h.aux_sym_208 (x := Pi.single i 1) ?_⟩
    rw [a]
    rcases eq_or_ne i j with rfl | e
    · refine Set.mem_of_eq_of_mem (funext fun l => ?_) hp
      rcases eq_or_ne l i with rfl | e
      · simp [aux_sym_7098, v0, p1]
      · simp [aux_sym_7098, aux_sym_6589, e]
    · refine Set.mem_of_eq_of_mem (funext fun l => ?_) (ih i (by have := Fin.val_ne_of_ne e; omega))
      simp [aux_sym_7098, e.symm]
def aux_sym_2504 (D : AuxStruct249 σ) : Prop := D.aux_sym_3136 ∧ 1 ∈ D.P ∧ ∀ j, Pi.single j 1 ∈ D.P
theorem aux_exists_lem_384 (D : AuxStruct249 σ) (c : D.aux_sym_3136) : ∃ D' : AuxStruct249 σ, aux_sym_2504 D' ∧ D'.F 0 ∉ D'.I := by
  obtain ⟨D, c, m, e⟩ := aux_lt_lem_991 D c (D.M + 1)
  replace e := fun j => e j (m ▸ j.2)
  have := D.prime
  obtain ⟨p, hp, z⟩ := D.dense (∏ j, X j) _ (IsHomogeneous.prod _ _ _ fun j _ => isHomogeneous_X _ j) fun m =>
    let ⟨j, _, m⟩ := Ideal.IsPrime.prod_mem_iff.1 m; aux_lem_24213 c j m
  replace z : ∀ j, p j ≠ 0 := by simpa [Finset.prod_eq_zero_iff] using z
  obtain ⟨j, hj⟩ := Function.ne_iff.1 fun k => hp.1 (D.nd p hp.2.1 k)
  obtain ⟨t, t0, tt⟩ : ∃ t : Fin (D.M + 1) → Fin (D.M + 1), t 0 = j ∧ ∀ l, t (t l) = l :=
    ⟨Equiv.swap 0 j, Equiv.swap_apply_left _ _, Equiv.swap_apply_self _ _⟩
  obtain ⟨s, hs⟩ : ∃ s : (Fin (D.M + 1) → σ.Q) → Fin (D.M + 1) → AuxStruct153 D.M σ.Q, ∀ v l, s v l = C (v l) * X (t l) := ⟨_, fun _ _ => rfl⟩
  have s1 : ∀ v l, (s v l).IsHomogeneous 1 := fun v l => hs v l ▸ (isHomogeneous_X _ _).C_mul _
  have s2 : ∀ v w l, v l * w (t l) = 1 → bind₁ (s w) (s v l) = X l := fun v w l e => by
    rw [hs, map_mul, bind₁_C_right, bind₁_X_right, hs, tt, ← mul_assoc, ← map_mul, e, map_one, one_mul]
  have aux_sym_7098 : ∀ (v x : Fin (D.M + 1) → σ.Q) l, AuxNs283 (s v) x l = v l * x (t l) := fun v x l => by simp [AuxNs283, hs]
  obtain ⟨h, a, b⟩ := aux_sym_378 D (s p) (s fun l => (p (t l))⁻¹) (s1 _) (s1 _) (fun l => s2 _ _ l (by rw [tt, mul_inv_cancel₀ (z l)]))
    (fun l => s2 _ _ l (inv_mul_cancel₀ (z _))) (fun x k l => aux_sym_7098 _ x l ▸ aux_lem_16807 (hp.2.2.1 l) (k _))
    fun x k l => aux_sym_7098 _ x l ▸ aux_lem_16807 (aux_lem_7421 (hp.2.2.1 _)) (k _)
  refine ⟨h.aux_sym_10990, ⟨h.aux_sym_7045 c, h.aux_sym_208 (x := 1) ?_, fun i : Fin (D.M + 1) => h.aux_sym_208 (x := Pi.single i 1) ?_⟩, fun k => ?_⟩
  · rw [a]
    exact (funext fun l => by simp [aux_sym_7098] : p = AuxNs283 (s p) 1) ▸ hp
  · rw [a]
    refine Set.mem_of_eq_of_mem (funext fun l => ?_) (aux_lem_17964 _ (e (t i)) (z (t i)) (hp.2.2.1 _))
    rcases eq_or_ne l (t i) with rfl | n
    · simp [aux_sym_7098, tt]
    · have : t l ≠ i := fun y => n (by rw [← y, tt])
      simp [aux_sym_7098, n, this]
  · have := (congrFun (h.aux_sym_110 hp.2.1) 0).symm.trans (h.aeval_eq_zero_lem_12 hp.2.1 _ k)
    rw [b, Pi.smul_apply, aux_sym_7098, t0] at this
    exact mul_ne_zero h.c0 (mul_ne_zero (inv_ne_zero (z _)) hj) this
def S (D : AuxStruct249 σ) : Set σ.Q := {u | ∃ x, (x ∈ D.P ∧ x 0 = 1) ∧ ∃ j, x j = u}
theorem aux_lem_28558 (aux_sym_3724 : auxDef_11151) (D : AuxStruct249 σ) (c : D.aux_sym_3136) : ∃ D' : AuxStruct249 σ, aux_sym_2504 D' ∧ aux_sym_7622 (adjoin ℚ (S D')) D'.I D'.F := by
  obtain ⟨D, ⟨c, e⟩, n⟩ := aux_exists_lem_384 D c
  obtain ⟨a, F, a0, hF, d⟩ := aux_sym_3724 ℚ σ.Q (adjoin ℚ (S D)) D.M D.δ D.I D.F {x | (x ∈ D.P ∧ x 0 = 1) ∧ aux_sym_387 D.F x 0 ≠ 0} D.prime D.hom
    (aux_sym_2222 _) D.nd (fun G e g m => by
      obtain ⟨x, hx, x0, z⟩ := eval_ne_zero_lem_22 c 0 (g.mul (aux_sym_2222 _ 0)) fun k => (D.prime.mem_or_mem k).elim m n
      rw [map_mul, mul_ne_zero_iff] at z
      exact ⟨x, ⟨⟨hx, x0⟩, z.2⟩, z.1⟩) fun x ⟨hx, z⟩ => ⟨hx.1.2.1, fun j => subset_adjoin _ _ ⟨x, hx, j, rfl⟩, by
      obtain ⟨a, ha⟩ := D.aux_sym_472 x hx.1
      have a0 : a ≠ 0 := fun k => ha.1 (by rw [k, zero_smul])
      have z : (a • aux_sym_387 D.F x) 0 ≠ 0 := mul_ne_zero a0 z
      exact ⟨_, mul_ne_zero (inv_ne_zero z) a0, fun j => subset_adjoin _ _ ⟨_, aux_eq_lem_14926 _ ha z, j, (mul_assoc _ _ _).symm⟩⟩⟩
  have i : ∀ x : Fin (D.M + 1) → σ.Q, AuxNs283 (R := σ.Q) X x = x := fun x => funext (aeval_X x)
  let h : AuxNs4578 D := ⟨X, X, F, isHomogeneous_X _, isHomogeneous_X _, bind₁_X_right _, bind₁_X_right _, fun x k => (i x).symm ▸ k,
    fun x k => (i x).symm ▸ k, D.I, fun G => by simp, fun j => (hF j).1, a, a0, fun j => by simpa using (hF j).2⟩
  have p : h.pre.P = D.P := Set.ext fun x => ⟨fun k => i x ▸ h.aux_mem_lem_2700 k, fun k => i x ▸ h.aux_sym_9110 k⟩
  have q : S h.aux_sym_10990 = S D := Set.ext fun u => exists_congr fun x => and_congr_left' (and_congr_left' (Set.ext_iff.1 p x))
  exact ⟨h.aux_sym_10990, ⟨h.aux_sym_7045 c, p.ge e.1, fun j => p.ge (e.2 j)⟩, q ▸ d⟩
theorem aux_lem_20333 {M : ℕ} {k Q : Type} [Field k] [Field Q] [Algebra k Q] {E : IntermediateField k Q} {I : Ideal (AuxStruct153 M Q)}
    {F : Fin (M + 1) → AuxStruct153 M Q} (h : aux_sym_7622 E I F) : ∃ T : Finset Q, (∀ a ∈ T, a ∈ E) ∧ ∀ E' : IntermediateField k Q, (∀ a ∈ T, a ∈ E') → aux_sym_7622 E' I F := by
  classical
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := AuxStruct153 M Q) (MvPolynomial.map (algebraMap E Q) ''
    (I.comap (MvPolynomial.map (algebraMap E Q)) : Set (AuxStruct153 M E)))).1 (IsNoetherian.noetherian _)
  replace s2 : I = Submodule.span (AuxStruct153 M Q) s := h.2.symm.trans s2
  refine ⟨s.biUnion coeffs ∪ Finset.univ.biUnion fun j => (F j).coeffs, fun a ha => ?_, fun E' e => ⟨fun j α => ?_,
    le_antisymm Ideal.map_comap_le (s2.trans_le (Submodule.span_le.2 fun p hp => ?_))⟩⟩
  · rcases Finset.mem_union.1 ha with ha | ha <;> obtain ⟨p, hp, ha⟩ := Finset.mem_biUnion.1 ha <;>
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
    · obtain ⟨q, -, rfl⟩ := s1 hp
      rw [coeff_map]; exact (q.coeff α).2
    · exact h.1 p α
  · by_cases z : (F j).coeff α = 0
    · rw [z]; exact zero_mem _
    · exact e _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, mem_coeffs_iff.2 ⟨α, mem_support_iff.2 z, rfl⟩⟩))
  · obtain ⟨q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap E' Q) (x := p)).2 fun a ha =>
      ⟨⟨a, e a (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, hp, ha⟩))⟩, rfl⟩
    exact Ideal.mem_map_of_mem _ (s2.ge (Submodule.subset_span hp))
theorem aux_sym_7269 (D : AuxStruct249 σ) (c : D.aux_sym_3136) : ∃ x, (x ∈ D.P ∧ x 0 = 1) ∧ Tendsto (fun i => aux_decl_372 (aux_sym_5381 x i)) σ.U atTop := by
  have m : 0 < D.M := by
    have := D.dim.ge.trans ((trdeg_le_of_surjective _ (Ideal.Quotient.mkₐ_surjective σ.Q D.I)).trans_eq trdeg_of_isDomain)
    rw [Cardinal.lift_id, Cardinal.mk_fin, Nat.cast_le] at this
    have := D.pos
    omega
  obtain ⟨j, aux_sym_3336⟩ : ∃ j : Fin (D.M + 1), j ≠ 0 := ⟨Fin.last _, fun e => m.ne' (congrArg Fin.val e)⟩
  obtain ⟨V, hV⟩ := aux_sym_8402 D.I
  have := D.prime
  obtain ⟨z, hz⟩ := σ.aux_decl_431 (fun n i (z : Fin (D.M + 1) → aux_sym_7787) => (z 0 = 1 ∧ z ∈ V i ∧ (∀ l, ∃ q : ℚ, z l = q) ∧
    ∃ (m n : ℕ) (c : aux_sym_7787), m < n ∧ (aux_sym_387 (D.f i))^[n] z = c • (aux_sym_387 (D.f i))^[m] z) ∧ (n : ℝ) ≤ aux_decl_372 z)
    (fun n n' i z l h => ⟨h.1, (Nat.cast_le.2 l).trans h.2⟩) fun n => by
      have l : ∀ a : σ.Q, (X j - C a * X 0 : AuxStruct153 D.M σ.Q).IsHomogeneous 1 := fun a =>
        (isHomogeneous_X _ j).sub ((isHomogeneous_X _ 0).C_mul a)
      obtain ⟨x, hx, x0, e⟩ := eval_ne_zero_lem_22 c 0 (IsHomogeneous.prod (aux_sym_4789 n).toFinset _ _ fun a _ => l (algebraMap aux_sym_7787 σ.Q a)) fun k => by
        obtain ⟨a, -, k⟩ := Ideal.IsPrime.prod_mem_iff.1 k
        simpa [aux_sym_3336.symm] using congrArg (eval (Pi.single j 1)) (c.1 _ k (l _))
      rw [map_prod, Finset.prod_ne_zero_iff] at e
      have e' : ∀ᶠ i in σ.U, ∀ a ∈ (aux_sym_4789 n).toFinset, ¬ σ.rep (x j) i = a := (eventually_all_finset _).2 fun a ha =>
        Ultrafilter.eventually_not.2 fun k => e a ha (by
          have : x j = algebraMap aux_sym_7787 σ.Q a := σ.eventually_iff_lem_21.2 ((k.and (σ.aux_lem_23897 a)).mono fun _ k => k.1.trans k.2.symm)
          simp [x0, this])
      filter_upwards [e', σ.aux_lem_21447, (hV x).1 hx.2.1, eventually_all.2 hx.2.2.1, hx.2.2.2] with i e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595
      have aux_sym_8197 : aux_sym_5381 x i 0 = 1 := by rw [aux_sym_5381, x0, e2]
      refine ⟨aux_sym_5381 x i, ⟨aux_sym_8197, aux_sym_7858, aux_sym_755, aux_sym_6595⟩, le_of_not_ge fun k => e1 _ ((Set.Finite.mem_toFinset _).2 ⟨aux_sym_755 j, ?_⟩) rfl⟩
      have h_step_33036 : ![1, σ.rep (x j) i] = aux_sym_5381 x i ∘ ![0, j] := funext (Fin.forall_fin_two.2 ⟨aux_sym_8197.symm, rfl⟩)
      exact (congrArg aux_decl_372 h_step_33036).trans_le ((aux_le_lem_6177 (aux_sym_5381 x i) ![0, j]).trans k)
  obtain ⟨x, hx⟩ := eventually_eq_lem_41 z
  have k := fun n => ((hz n).and hx).mono fun i h => (congrArg (fun z => (z 0 = 1 ∧ z ∈ V i ∧ (∀ l, ∃ q : ℚ, z l = q) ∧
    ∃ (m n : ℕ) (c : aux_sym_7787), m < n ∧ (aux_sym_387 (D.f i))^[n] z = c • (aux_sym_387 (D.f i))^[m] z) ∧ (n : ℝ) ≤ aux_decl_372 z) h.2).mpr h.1
  have x0 : x 0 = 1 := σ.eventually_iff_lem_21.2 (((k 0).and σ.aux_lem_21447).mono fun _ h => h.1.1.1.trans h.2.symm)
  exact ⟨x, ⟨⟨fun e => one_ne_zero (x0.symm.trans (congrFun e 0)), (hV x).2 ((k 0).mono fun _ h => h.1.2.1),
    fun l => (k 0).mono fun _ h => h.1.2.2.1 l, (k 0).mono fun _ h => h.1.2.2.2⟩, x0⟩,
    tendsto_atTop.2 fun r => (k ⌈r⌉₊).mono fun _ h => (Nat.le_ceil r).trans h.2⟩

theorem aux_sym_7649 (aux_sym_3724 : auxDef_11151) : auxDef_12162 := fun σ D c => by
  obtain ⟨D, ⟨c, e⟩, d⟩ := aux_lem_28558 aux_sym_3724 D c
  obtain ⟨T, t1, t2⟩ := aux_lem_20333 d
  obtain ⟨x, hx, t⟩ := aux_sym_7269 D c
  choose W aux_sym_3055 aux_sym_2416 using fun a : T => exists_finset_of_mem_adjoin (t1 a.1 a.2)
  choose z aux_sym_7014 l aux_sym_619 using fun q : Σ a : T, W a => aux_sym_3055 q.1 q.2.2
  let g := Fintype.equivFin (Option (Σ a : T, W a))
  obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ : ∃ y : Fin _ → Fin (D.M + 1) → σ.Q, (∀ i, y i ∈ D.P ∧ y i 0 = 1) ∧ y (g none) = x ∧ ∀ q, y (g (some q)) = z q :=
    ⟨fun i => (g.symm i).elim x z, fun i => by
      beta_reduce
      cases g.symm i
      exacts [hx, aux_sym_7014 _], by simp, fun q => by simp⟩
  let σ' : AuxStruct286 := ⟨σ.I, σ.U, fun i => aux_decl_372 (aux_sym_5381 y.uncurry i), tendsto_atTop_mono (fun i => by
    rw [← y2]; exact aux_le_lem_6177 (aux_sym_5381 y.uncurry i) fun j => (g none, j)) t⟩
  have d : aux_sym_7622 (adjoin ℚ (Set.range y.uncurry)) D.I D.F := t2 _ fun a ha => adjoin.mono ℚ _ (Set.range y.uncurry) (fun u hu =>
    ⟨(g (some ⟨⟨a, ha⟩, u, hu⟩), l ⟨⟨a, ha⟩, u, hu⟩), (congrFun (h_step_28263 _) _).trans (aux_sym_619 _)⟩) (aux_sym_2416 ⟨a, ha⟩)
  exact ⟨σ', ⟨{
    M := D.M, δ := D.δ, two := D.two, f := D.f, fld_2081 := D.fld_2081, F := D.F, lim := D.lim, I := D.I, prime := D.prime, hom := D.hom
    maps := D.maps, nd := D.nd, κ := D.κ, pos := D.pos, dim := D.dim, aux_sym_472 := D.aux_sym_472, dense := D.dense, aux_sym_7045 := c, frame := e
    s := _, y := y, mem := aux_sym_2778, one := σ'.aux_eq_lem_10624, aux_sym_3724 := d }⟩⟩

end
end AuxNs5267.AuxNs223
