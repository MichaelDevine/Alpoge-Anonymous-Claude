import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly45
import Proofs.Derivation.DerivationMvpolyPoly12
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationMem
set_option autoImplicit false

namespace AuxNs5267.AuxNs223
open MvPolynomial IntermediateField Filter aux_sym_10583 AuxNs
noncomputable section
variable {σ : AuxStruct286} {τ τ' : Type}

def AuxNs283 {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a : τ → MvPolynomial τ' R) (x : τ' → L) : τ → L := fun j => aeval x (a j)
theorem aux_eq_lem_1749 {k L : Type} [Field k] [CommRing L] [Algebra k L] {a : τ → MvPolynomial τ' k} {d : ℕ} (h : ∀ j, (a j).IsHomogeneous d)
    (c : L) (x : τ' → L) : AuxNs283 a (c • x) = c ^ d • AuxNs283 a x := funext fun j => aeval_eq_lem_165 (h j) c x
theorem aeval_eq_of_mvpoly_lem_229 {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a : τ → MvPolynomial τ' R) (x : τ' → L) (G : MvPolynomial τ R) :
    aeval (AuxNs283 a x) G = aeval x (bind₁ a G) := (aeval_bind₁ x a G).symm
theorem aux_lem_5346 {k L : Type} [Field k] [CommRing L] [Algebra k L] {I : Ideal (MvPolynomial τ k)} (h : Hom I) {x : τ → L}
    (hx : ∀ G ∈ I, aeval x G = 0) (c : L) : ∀ G ∈ I, aeval (c • x) G = 0 := fun G g => by
  rw [← sum_homogeneousComponent G, map_sum]
  exact Finset.sum_eq_zero fun m _ => by rw [aeval_eq_lem_165 (homogeneousComponent_isHomogeneous m G), hx _ (h G g m), mul_zero]

def aux_sym_212 (p : MvPolynomial τ σ.Q) (i : σ.I) : MvPolynomial τ aux_sym_7787 := ∑ α ∈ p.support, monomial α (σ.rep (p.coeff α) i)
def aux_sym_5381 (x : τ → σ.Q) (i : σ.I) : τ → aux_sym_7787 := fun j => σ.rep (x j) i
theorem eventually_coeff_eq_of_mvpoly_lem (p : MvPolynomial τ σ.Q) (α : τ →₀ ℕ) : ∀ᶠ i in σ.U, σ.rep (p.coeff α) i = (aux_sym_212 p i).coeff α := by
  classical
  simp only [aux_sym_212, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · exact .of_forall fun _ => rfl
  · rw [notMem_support_iff.1 h]; exact σ.aux_lem_22072
theorem of_mvpoly_lem_248 {p : MvPolynomial τ σ.Q} {d : ℕ} (h : p.IsHomogeneous d) (i : σ.I) : (aux_sym_212 p i).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun _ a => isHomogeneous_monomial _ (by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n))
theorem eventually_aeval_eq_of_mvpoly_lem_3 (p : MvPolynomial τ σ.Q) (x : τ → σ.Q) : ∀ᶠ i in σ.U, σ.rep (aeval x p) i = aeval (aux_sym_5381 x i) (aux_sym_212 p i) := by
  have e : ∀ a : σ.Q, Germ.coeRingHom (σ.U : Filter σ.I) (σ.rep a) = a := σ.aux_eq_lem_15725
  refine (σ.eventually_eq_lem_4 (a := aeval x p) (f := ∑ α ∈ p.support, σ.rep (p.coeff α) * ∏ j ∈ α.support, σ.rep (x j) ^ α j) ?_).mono fun i h => ?_
  · change _ = Germ.coeRingHom (σ.U : Filter σ.I) _
    simp only [map_sum, map_mul, map_prod, map_pow, e]
    rw [aeval_def, eval₂_eq]; rfl
  · rw [h, aux_sym_212, map_sum]
    simp only [aeval_monomial, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]; rfl
theorem eventually_eq_of_mvpoly_lem_8 [Finite τ] (a : τ → MvPolynomial τ' σ.Q) (x : τ' → σ.Q) :
    ∀ᶠ i in σ.U, aux_sym_5381 (AuxNs283 a x) i = AuxNs283 (fun j => aux_sym_212 (a j) i) (aux_sym_5381 x i) :=
  (eventually_all.2 fun j => eventually_aeval_eq_of_mvpoly_lem_3 (a j) x).mono fun _ h => funext h
theorem eventually_eq_lem_5 [Finite τ] (c : σ.Q) (x : τ → σ.Q) : ∀ᶠ i in σ.U, aux_sym_5381 (c • x) i = σ.rep c i • aux_sym_5381 x i :=
  (eventually_all.2 fun j => σ.aux_lem_18978 c (x j)).mono fun _ h => funext h
theorem aux_sym_2222 (D : AuxStruct28 σ) (j) : (D.F j).IsHomogeneous D.δ := fun α h => by_contra fun n => by
  obtain ⟨i, a, b⟩ := ((D.lim j α).and (σ.eventually_iff_lem_3 ((D.F j).coeff α))).exists
  exact h (b.1 (a.trans (by_contra fun e => n (D.fld_2081 i j e))))
theorem aux_eq_lem_105 (D : AuxStruct28 σ) : ∀ᶠ i in σ.U, D.f i = fun j => aux_sym_212 (D.F j) i := by
  refine (eventually_all.2 fun j => (eventually_all_finite (Finsupp.finite_of_degree_le D.δ)).2 fun α _ =>
    (D.lim j α).and (eventually_coeff_eq_of_mvpoly_lem (D.F j) α)).mono fun i h => funext fun j => MvPolynomial.ext _ _ fun α => ?_
  by_cases e : α.degree = D.δ
  · exact (h j α e.le).1.symm.trans (h j α e.le).2
  · exact ((D.fld_2081 i j).coeff_eq_zero e).trans ((of_mvpoly_lem_248 (aux_sym_2222 D j) i).coeff_eq_zero e).symm
theorem eventually_eq_lem_24 (D : AuxStruct28 σ) (x : Fin (D.M + 1) → σ.Q) : ∀ᶠ i in σ.U, aux_sym_5381 (aux_sym_387 D.F x) i = aux_sym_387 (D.f i) (aux_sym_5381 x i) := by
  filter_upwards [aux_eq_lem_105 D, eventually_eq_of_mvpoly_lem_8 D.F x] with i a b
  rw [a]; exact b
theorem eventually_eq_lem_41 [Finite τ] (z : σ.I → τ → aux_sym_7787) : ∃ x : τ → σ.Q, ∀ᶠ i in σ.U, aux_sym_5381 x i = z i :=
  ⟨fun j => ((fun i => z i j : σ.I → aux_sym_7787) : σ.Q), (eventually_all.2 fun j => σ.aux_eq_lem_16547 fun i => z i j).mono fun _ h => funext h⟩
theorem aux_sym_4951 [Finite τ] {Φ : σ.I → (τ → aux_sym_7787) → Prop} (h : ∀ x : τ → σ.Q, ∀ᶠ i in σ.U, Φ i (aux_sym_5381 x i)) : ∀ᶠ i in σ.U, ∀ z, Φ i z := by
  have : ∀ i, ∃ z, Φ i z → ∀ z', Φ i z' := fun i => by
    by_cases a : ∀ z', Φ i z'
    · exact ⟨0, fun _ => a⟩
    · obtain ⟨z, a⟩ := not_forall.1 a
      exact ⟨z, fun b => (a b).elim⟩
  choose z hz using this
  obtain ⟨x, hx⟩ := eventually_eq_lem_41 z
  filter_upwards [h x, hx] with i a b
  exact hz i (b ▸ a)
theorem aux_sym_8402 [Finite τ] (I : Ideal (MvPolynomial τ σ.Q)) :
    ∃ V : σ.I → Set (τ → aux_sym_7787), ∀ x : τ → σ.Q, I ≤ aux_sym_407 σ.Q x ↔ ∀ᶠ i in σ.U, aux_sym_5381 x i ∈ V i := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian I
  refine ⟨fun i => {z | ∀ g ∈ s, aeval z (aux_sym_212 g i) = 0}, fun x => Submodule.span_le.trans
    (Iff.trans (forall₂_congr fun g _ => ?_) (eventually_all_finset s).symm)⟩
  have e : ∀ᶠ i in σ.U, aeval (aux_sym_5381 x i) (aux_sym_212 g i) = 0 ↔ aeval x g = 0 := by
    filter_upwards [eventually_aeval_eq_of_mvpoly_lem_3 g x, σ.eventually_iff_lem_3 (aeval x g)] with i a b
    rwa [← a]
  exact ⟨fun h => e.mono fun _ a => a.2 h, fun h => let ⟨_, a, b⟩ := (h.and e).exists; b.1 a⟩
theorem aux_sym_8607 {k : Type} [Field k] (V : Set (τ' → k)) (f' : (τ' → k) → τ' → k) (f : (τ → k) → τ → k) (a : (τ' → k) → τ → k) {δ d : ℕ}
    (hf : ∀ (c : k) y, f (c • y) = c ^ δ • f y) (ha : ∀ (c : k) x, a (c • x) = c ^ d • a x)
    (h : ∀ z ∈ V, f' z ∈ V ∧ ∃ c : k, c ≠ 0 ∧ a (f' z) = c • f (a z)) {z} (hz : z ∈ V) {m n : ℕ} {c : k}
    (e : f'^[n] z = c • f'^[m] z) : ∃ c' : k, f^[n] (a z) = c' • f^[m] (a z) := by
  have l : ∀ n, f'^[n] z ∈ V ∧ ∃ c : k, c ≠ 0 ∧ a (f'^[n] z) = c • f^[n] (a z) := fun n => by
    induction n with
    | zero => exact ⟨hz, 1, one_ne_zero, (one_smul _ _).symm⟩
    | succ n ih =>
      obtain ⟨v, c, c0, e⟩ := ih
      obtain ⟨v', c', c1, e'⟩ := h _ v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨v', c' * c ^ δ, mul_ne_zero c1 (pow_ne_zero _ c0), by rw [e', e, hf, mul_smul]⟩
  obtain ⟨-, p, p0, hp⟩ := l n
  obtain ⟨-, q, -, hq⟩ := l m
  exact ⟨p⁻¹ * (c ^ d * q), by rw [mul_smul, mul_smul, ← hq, ← ha, ← e, hp, inv_smul_smul₀ p0]⟩
theorem aux_le_lem_5186 (D : AuxStruct28 σ) {x : Fin (D.M + 1) → σ.Q} (h : D.I ≤ aux_sym_407 σ.Q x) : D.I ≤ aux_sym_407 σ.Q (aux_sym_387 D.F x) := fun G g =>
  (aeval_eq_of_mvpoly_lem_229 D.F x G).trans (h (D.maps G g))
theorem aux_mem_lem_100 (D D' : AuxStruct28 σ) (a : Fin (D.M + 1) → AuxStruct153 D'.M σ.Q) {d : ℕ} (ha : ∀ j, (a j).IsHomogeneous d)
    (h : ∀ x : Fin (D'.M + 1) → σ.Q, D'.I ≤ aux_sym_407 σ.Q x → ∃ c : σ.Q, c ≠ 0 ∧ AuxNs283 a (aux_sym_387 D'.F x) = c • aux_sym_387 D.F (AuxNs283 a x)) {x} (hx : x ∈ D'.P)
    (h0 : AuxNs283 a x ≠ 0) (h1 : D.I ≤ aux_sym_407 σ.Q (AuxNs283 a x)) (h2 : ∀ j, aux_sym_9152 (AuxNs283 a x j)) : AuxNs283 a x ∈ D.P := by
  obtain ⟨V, hV⟩ := aux_sym_8402 D'.I
  have E : ∀ᶠ i in σ.U, ∀ z ∈ V i, aux_sym_387 (D'.f i) z ∈ V i ∧ ∃ c : aux_sym_7787, c ≠ 0 ∧
      AuxNs283 (fun j => aux_sym_212 (a j) i) (aux_sym_387 (D'.f i) z) = c • aux_sym_387 (D.f i) (AuxNs283 (fun j => aux_sym_212 (a j) i) z) :=
    aux_sym_4951 fun x => Ultrafilter.eventually_imp.2 fun v => by
      have v := (hV x).2 v
      obtain ⟨c, c0, e⟩ := h x v
      filter_upwards [(hV _).1 (aux_le_lem_5186 D' v), eventually_eq_lem_24 D' x, eventually_eq_of_mvpoly_lem_8 a (aux_sym_387 D'.F x), eventually_eq_of_mvpoly_lem_8 a x, eventually_eq_lem_24 D (AuxNs283 a x),
        eventually_eq_lem_5 c (aux_sym_387 D.F (AuxNs283 a x)), σ.eventually_iff_lem_3 c] with i e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595 aux_sym_8197 h_step_33036
      rw [← e2, ← aux_sym_7858, ← aux_sym_755, ← aux_sym_6595]
      exact ⟨e1, _, fun z => c0 (h_step_33036.1 z), by rw [e, aux_sym_8197]⟩
  refine ⟨h0, h1, h2, ?_⟩
  filter_upwards [E, (hV x).1 hx.2.1, hx.2.2.2, eventually_eq_of_mvpoly_lem_8 a x] with i e1 e2 ⟨m, n, c, aux_sym_6281, aux_sym_7858⟩ aux_sym_755
  obtain ⟨c', e⟩ := aux_sym_8607 (V i) _ _ _ (aux_eq_lem_1749 (D.fld_2081 i)) (aux_eq_lem_1749 fun j => of_mvpoly_lem_248 (ha j) i) e1 e2 aux_sym_7858
  rw [← aux_sym_755] at e
  exact ⟨m, n, c', aux_sym_6281, e⟩

theorem aux_lem_30833 (q : ℚ) : aux_sym_9152 (q : σ.Q) := (σ.aux_lem_23897 q).mono fun _ h => ⟨q, by rwa [map_ratCast] at h⟩
theorem aux_lem_14189 {a b : σ.Q} (h : aux_sym_9152 a) (h' : aux_sym_9152 b) : aux_sym_9152 (a + b) := by
  filter_upwards [h, h', σ.aux_lem_10383 a b] with i ⟨p, e⟩ ⟨q, e'⟩ e2
  exact ⟨p + q, by rw [e2, e, e', Rat.cast_add]⟩
theorem aux_lem_16807 {a b : σ.Q} (h : aux_sym_9152 a) (h' : aux_sym_9152 b) : aux_sym_9152 (a * b) := by
  filter_upwards [h, h', σ.aux_lem_18978 a b] with i ⟨p, e⟩ ⟨q, e'⟩ e2
  exact ⟨p * q, by rw [e2, e, e', Rat.cast_mul]⟩
theorem aux_lem_7421 {a : σ.Q} (h : aux_sym_9152 a) : aux_sym_9152 a⁻¹ := by
  filter_upwards [h, σ.aux_lem_8840 a] with i ⟨p, e⟩ e2
  exact ⟨p⁻¹, by rw [e2, e, Rat.cast_inv]⟩
theorem aux_lem_12570 {a : σ.Q} (h : aux_sym_9152 a) : aux_sym_9152 (-a) := by simpa using aux_lem_16807 (aux_lem_30833 (-1)) h
theorem aux_lem_17964 (D : AuxStruct28 σ) {x} (hx : x ∈ D.P) {c : σ.Q} (c0 : c ≠ 0) (r : aux_sym_9152 c) : c • x ∈ D.P := by
  have e : ∀ y : Fin (D.M + 1) → σ.Q, AuxNs283 (fun j => C c * X j) y = c • y := fun y => funext fun j => by simp [AuxNs283]
  have := aux_mem_lem_100 D D (fun j => C c * X j) (fun j => (isHomogeneous_X _ j).C_mul c) (fun y _ => ⟨c * (c ^ D.δ)⁻¹,
    mul_ne_zero c0 (inv_ne_zero (pow_ne_zero _ c0)), by
      rw [e, e, mul_smul]
      exact congrArg _ ((eq_inv_smul_iff₀ (pow_ne_zero _ c0)).2 (aux_eq_lem_1749 (aux_sym_2222 D) c y).symm)⟩) hx
  rw [e] at this
  exact this (smul_ne_zero c0 hx.1) (aux_lem_5346 D.hom hx.2.1 c) fun j => aux_lem_16807 r (hx.2.2.1 j)
theorem aux_eq_lem_14926 (D : AuxStruct28 σ) {x} (hx : x ∈ D.P) {j} (h : x j ≠ 0) : (x j)⁻¹ • x ∈ D.P ∧ ((x j)⁻¹ • x) j = 1 :=
  ⟨aux_lem_17964 D hx (inv_ne_zero h) (aux_lem_7421 (hx.2.2.1 j)), inv_mul_cancel₀ h⟩
theorem aux_le_lem_6177 [Fintype τ] [Fintype τ'] (x : τ → aux_sym_7787) (g : τ' → τ) : aux_decl_372 (x ∘ g) ≤ aux_decl_372 x :=
  (aux_eq_lem_7967 (aux_sym_349.gen x) fun i => ⟨x (g i), aux_sym_349.aux_sym_6336 x _⟩).trans_le
    (div_le_div_of_nonneg_right (Height.logHeight_comp_le g fun i => (⟨x i, aux_sym_349.aux_sym_6336 x i⟩ : (aux_sym_349.gen x).F)) (Nat.cast_nonneg _))
theorem aux_sym_4789 (B : ℝ) : {a : aux_sym_7787 | (∃ q : ℚ, a = q) ∧ aux_decl_372 ![1, a] ≤ B}.Finite := by_contra fun h => by
  let e := Set.Infinite.natEmbedding _ h
  obtain ⟨m, n, aux_sym_6281, c, hc⟩ := aux_sym_10109.aux_ne_lem_163 ⟨⊥, inferInstance⟩ (fun n => ![1, (e n).1])
    (fun n => Fin.forall_fin_two.2 ⟨one_mem _, by obtain ⟨q, hq⟩ := (e n).2.1; exact hq ▸ SubfieldClass.ratCast_mem _ q⟩)
    (fun n z => one_ne_zero (congrFun z 0)) B fun n => (e n).2.2
  have c1 : (1 : aux_sym_7787) = c * 1 := congrFun hc 0
  have c2 : (e m).1 = c * (e n).1 := congrFun hc 1
  exact aux_sym_6281 (e.injective (Subtype.ext (by rw [c2, ← mul_one c, ← c1, one_mul])))

end
end AuxNs5267.AuxNs223
