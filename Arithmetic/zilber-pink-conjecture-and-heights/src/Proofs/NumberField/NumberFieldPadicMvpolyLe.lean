import Proofs.Galois.GaloisIntermediateFieldNumberField56
import Proofs.Padic.PadicMatrixTraceEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.B
open Matrix NumberField Module L aux_sym_6929.AuxNs1318
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_10278 (aux_sym_9701)
section
variable {X a b : ℝ} {e f : ℕ} (x : 2 ≤ X)
include x
theorem aux_sym_4811 (p : a ≤ X ^ e) (q : b ≤ X ^ f) : a + b ≤ X ^ (e + f + 1) := by
  have := pow_le_pow_right₀ (one_le_two.trans x) (Nat.le_add_right e f)
  have := pow_le_pow_right₀ (one_le_two.trans x) (Nat.le_add_left f e)
  rw [pow_succ]; nlinarith [pow_pos (two_pos.trans_le x) (e + f)]
theorem aux_le_lem_4120 (p : a ≤ X ^ e) (q : b ≤ X ^ f) (o : 0 ≤ b := by positivity) : a * b ≤ X ^ (e + f) :=
  pow_add X e f ▸ mul_le_mul p q o (pow_pos (two_pos.trans_le x) e).le
theorem aux_sym_7853 (c : ℕ) : (c : ℝ) ≤ X ^ c := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ two_pos.le x c)
omit x in
theorem aux_le_lem_5854 (p : a ≤ X ^ e) (k : ℕ) (o : 0 ≤ a := by positivity) : a ^ k ≤ X ^ (e * k) := pow_mul X e k ▸ pow_le_pow_left₀ o p k
end
theorem aux_lem_5392 {G β : Type} [Group G] [Finite β] (H : Subgroup G) (f : G → β) (h : ∀ a b, f a = f b → a⁻¹ * b ∈ H) :
    H.index ≠ 0 ∧ H.index ≤ Nat.card β := by
  have i : Function.Injective fun q : G ⧸ H => f q.out := fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']; exact QuotientGroup.eq.2 (h _ _ e)
  have := Finite.of_injective _ i
  exact ⟨Subgroup.index_ne_zero_of_finite, Nat.card_le_card_of_injective _ i⟩
theorem zmod_card_eq_lem_4 (n N : ℕ) : Nat.card (aux_sym_5046 n (ZMod N)) = N ^ n ^ 2 := (Nat.card_congr of.symm).trans (by simp [Nat.card_fun, ← pow_mul, pow_two])
theorem aux_le_lem_8318 {α : Type} {S : Set α} (f : α → ℕ) {n : ℕ} (h : ∀ a, f a ≤ n) (o : S.Nonempty) : ∃ a ∈ S, ∀ b ∈ S, f b ≤ f a :=
  have b : BddAbove (f '' S) := ⟨n, by rintro _ ⟨a, -, rfl⟩; exact h a⟩
  let ⟨a, p, e⟩ := Nat.sSup_mem (o.image f) b; ⟨a, p, fun c q => (le_csSup b ⟨c, q, rfl⟩).trans_eq e.symm⟩
theorem aux_iff_lem_1224 {n N : ℕ} (o : 0 < N) {A B : aux_sym_5046 n ℤ} :
    aux_sym_2711 N A B ↔ ∀ (l : ℕ) [Fact l.Prime], aux_sym_8252 ‖(N : ℚ_[l])‖ (aux_sym_274 (l := l) (aux_sym_3395 A) - aux_sym_274 (aux_sym_3395 B)) := by
  have e : ∀ (l : ℕ) [Fact l.Prime], aux_sym_274 (l := l) (aux_sym_3395 A) - aux_sym_274 (aux_sym_3395 B) = (aux_sym_3395 (A - B)).map (Rat.castHom _) := fun l _ =>
    Matrix.ext fun i j => by simp [aux_sym_274, aux_sym_3395]
  have := aux_iff_lem_1783 (A := aux_sym_3395 (A - B)) N (by positivity) (r := fun l => ‖(N : ℚ_[l])‖) fun l => by simp
  refine ⟨fun h l p => ?_, fun h i j => ?_⟩
  · choose c h using h
    rw [e]; exact this.2 ⟨of c, Matrix.ext fun i j => by simp [aux_sym_3395, h]⟩ ⟨l, p.out⟩
  · obtain ⟨c, h⟩ := this.1 fun l => by rw [← e]; exact h l
    exact ⟨c i j, by exact_mod_cast (show (N : ℚ) * (c i j : ℚ) = ((A - B) i j : ℤ) from congrFun₂ h i j).symm⟩
theorem aux_iff_lem_440 {k : AuxStruct297} {σ : aux_sym_5908} : σ ∈ aux_sym_2949 k ↔ ∀ a ∈ k, σ a = a := mem_fixingSubgroup_iff _
theorem aux_le_lem_4969 {k k' : AuxStruct297} (h : k ≤ k') : aux_sym_2949 k' ≤ aux_sym_2949 k := fixingSubgroup_antitone _ _ h
theorem aux_sym_1319 (k : AuxStruct297) [FiniteDimensional ℚ k] : NumberField k := ⟨⟩
section
variable {k : AuxStruct297} {A B : Subgroup (aux_sym_2949 k)} {r r' : ℕ}
def AuxNs231 (A : Subgroup (aux_sym_2949 k)) : Prop := ∃ k' : AuxStruct297, FiniteDimensional ℚ k' ∧ ∀ σ : aux_sym_2949 k, σ.1 ∈ aux_sym_2949 k' → σ ∈ A
def aux_sym_8272 (r : ℕ) (A : Subgroup (aux_sym_2949 k)) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) (σ : aux_sym_2949 k), q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → aux_sym_9078.aux_sym_6091.AuxNs3849 O σ.1 → σ ∈ A
theorem AuxNs231.aux_decl_208 (a : AuxNs231 A) (b : AuxNs231 B) : AuxNs231 (A ⊓ B) := by
  obtain ⟨⟨k₁, _, a⟩, k₂, _, b⟩ := And.intro a b
  exact ⟨k₁ ⊔ k₂, inferInstance, fun σ h => ⟨a σ (aux_le_lem_4969 le_sup_left h), b σ (aux_le_lem_4969 le_sup_right h)⟩⟩
theorem AuxNs231.mono (a : AuxNs231 A) (h : A ≤ B) : AuxNs231 B := a.imp fun _ a => ⟨a.1, fun σ b => h (a.2 σ b)⟩
theorem aux_sym_8272.mono (a : aux_sym_8272 r A) (h : A ≤ B) (d : r ∣ r') : aux_sym_8272 r' B := fun q O σ p n v i => h (a q O σ p (mt (·.trans d) n) v i)
theorem of_subgroup_lem_13 {N : Subgroup aux_sym_5908} (a : AuxNs4222 r N) (d : r ∣ r') : AuxNs4222 r' N := fun q O σ p n => a q O σ p (mt (·.trans d) n)
theorem aux_lt_lem_148 (h_step_21356 : numberFieldFinrankDef_77) (k : AuxStruct297) [FiniteDimensional ℚ k] : ∃ r, 0 < r ∧ AuxNs4222 r (aux_sym_2949 k) :=
  have := aux_sym_1319 k; ⟨_, Int.natAbs_pos.2 (discr_ne_zero k), (h_step_21356 k).2⟩
theorem AuxNs231.aux_sym_204 (h_step_21356 : numberFieldFinrankDef_77) (a : AuxNs231 A) : A.index ≠ 0 := by
  obtain ⟨k', _, a⟩ := a
  have := aux_sym_1319 k'
  have : (aux_sym_2949 k').FiniteIndex := ⟨(h_step_21356 k').1 ▸ finrank_pos.ne'⟩
  exact (Subgroup.finiteIndex_of_le (H := (aux_sym_2949 k').subgroupOf (aux_sym_2949 k)) a).index_ne_zero
theorem aux_sym_195 (aux_sym_1457 : auxDef_1838) (h_step_21356 : numberFieldFinrankDef_77) : ∃ c : ℕ, ∀ (k : AuxStruct297) [FiniteDimensional ℚ k] (A : Subgroup (aux_sym_2949 k)) (τ : aux_sym_2949 k) (r : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → AuxNs231 A → AuxNs4222 r (aux_sym_2949 k) → aux_sym_8272 r A → ∃ (p : ℕ) (v : AuxNs5604 p), ∃ g ∈ A, AuxNs2424.aux_sym_7783 v ∧ ¬ p ∣ r ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 2) ^ c := aux_sym_1457.imp fun c h k _ A τ r n aux_sym_6612 ⟨k', _, o⟩ u u' => by
  have := aux_sym_1319 k
  obtain ⟨p, v, a, b, -, ⟨g, d, e⟩, f⟩ := h (A.map (aux_sym_2949 k).subtype) τ r ∅ ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, aux_le_lem_4969 le_sup_left m⟩, o _ (aux_le_lem_4969 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) aux_sym_6612
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, (eq_inv_mul_iff_mul_eq.1 e).symm, by simpa [Subgroup.index_map_subtype, (h_step_21356 k).1] using f⟩
end
section
variable {D : AuxStruct54} {C : D.AuxNs171} {k : AuxStruct297} {y : aux_sym_3583 D.n ℝ} (R : AuxNs6127 C k y) {M N : ℕ} {σ τ s : aux_sym_2949 k}
theorem aux_sym_5702 (l : ℕ) [Fact l.Prime] (σ : aux_sym_2949 k) : aux_sym_5717 D.L (R.ϱ l σ) := (R.ex σ).elim fun u h => (R.lim σ u h l).1
variable {R}
theorem aux_lem_6239 (h : R.aux_sym_10149 N σ τ) (a b : aux_sym_2949 k) : R.aux_sym_10149 N (a * σ * b) (a * τ * b) := fun l _ => by
  have := (aux_sym_8736.mul (v := aux_sym_10744 l) (aux_sym_5702 R l a).2.1 (h l) one_pos.le (norm_nonneg _)).mul (aux_sym_5702 R l b).2.1 (by positivity) one_pos.le
  rwa [one_mul, mul_one, mul_sub, sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at this
theorem aux_lem_12902 (h : R.aux_sym_10149 N σ τ) : R.aux_sym_10149 N τ σ := fun l _ => neg_sub (R.ϱ l σ) _ ▸ of_matrix_lem_243 (v := aux_sym_10744 l) (h l)
theorem aux_lem_2650 (h : R.aux_sym_10149 N σ τ) (h' : R.aux_sym_10149 N τ s) : R.aux_sym_10149 N σ s := fun l _ =>
  sub_add_sub_cancel (R.ϱ l σ) (R.ϱ l τ) _ ▸ aux_sym_8736.add (v := aux_sym_10744 l) (h l) (h' l)
variable (R) in
def K (N : ℕ) : Subgroup (aux_sym_2949 k) where
  carrier := {σ | R.aux_sym_10149 N σ 1}
  one_mem' l _ i j := by simp
  mul_mem' {a b} p q := aux_lem_2650 (by simpa using aux_lem_6239 p 1 b) q
  inv_mem' {a} p := aux_lem_12902 (by simpa using aux_lem_6239 p a⁻¹ 1)
instance : (K R N).Normal := ⟨fun a p g => show R.aux_sym_10149 _ _ 1 by simpa using aux_lem_6239 p g g⁻¹⟩
theorem aux_iff_lem_1851 : R.aux_sym_10149 N σ τ ↔ τ⁻¹ * σ ∈ K R N :=
  ⟨fun h => show R.aux_sym_10149 _ _ 1 by simpa using aux_lem_6239 h τ⁻¹ 1, fun h => by simpa using aux_lem_6239 h τ 1⟩
theorem aux_sym_8480 (h : M ∣ N) : K R N ≤ K R M := fun _ a l _ i j => (a l i j).trans (norm_le_lem_221 h)
theorem norm_of_prime_lem_2 {l j : ℕ} [Fact l.Prime] (h : σ ∈ K R (l ^ j)) : aux_sym_8252 (‖(l : ℚ_[l])‖ ^ j) (R.ϱ l σ - 1) := by simpa using h l
theorem aux_sym_3679 {n l : ℕ} [Fact l.Prime] {r : ℝ} {X Y A B : aux_sym_5046 n ℚ_[l]} (p : aux_sym_8252 r (X - A)) (q : aux_sym_8252 r (Y - B)) : aux_sym_8252 r (X - Y) ↔ aux_sym_8252 r (A - B) :=
  ⟨fun h => (by abel : -(X - A) + (X - Y) + (Y - B) = A - B) ▸ (aux_sym_8736.add (v := aux_sym_10744 l) (of_matrix_lem_243 p) h).add q, fun h =>
    (by abel : X - A + (A - B) + -(Y - B) = X - Y) ▸ (aux_sym_8736.add (v := aux_sym_10744 l) p h).add (of_matrix_lem_243 q)⟩
theorem aux_iff_lem_1104 (o : 0 < N) {u} (h : C.AuxNs1714 σ.1 y y u) : σ ∈ K R N ↔ aux_sym_2711 N (u N) 1 := (forall₂_congr fun (l : ℕ) (_ : Fact l.Prime) => by
  exact aux_sym_3679 ((R.lim σ u h l).2 N o) fun i j => by simp [aux_sym_274, aux_sym_3395, one_apply]).trans (aux_iff_lem_1224 o).symm
variable (R)
theorem aux_ne_zero_lem_1136 (o : 0 < N) : (K R N).index ≠ 0 ∧ (K R N).index ≤ N ^ D.n ^ 2 := by
  choose u h using R.ex
  have : NeZero N := ⟨o.ne'⟩
  exact zmod_card_eq_lem_4 D.n N ▸ aux_lem_5392 _ (fun σ => (u σ N).map Int.cast) fun a b e => aux_iff_lem_1851.1 fun l _ =>
    (aux_sym_3679 ((R.lim b _ (h b) l).2 N o) ((R.lim a _ (h a) l).2 N o)).2 ((aux_iff_lem_1224 o).1 (fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)) l)
theorem aux_lem_21872 (o : 0 < N) : AuxNs231 (K R N) := (R.aux_sym_10587 N o).imp fun _ a => ⟨a.1, fun σ m => (a.2 σ m).elim fun _ b => (aux_iff_lem_1104 o b.1).2 b.2⟩
end
section
variable {n : ℕ} {F : Type} [Field F]
theorem aux_sym_161 {A : Type} [Ring A] {ε a b c d : A} (e : ε * ε = ε) (p : Commute ε a) (q : Commute ε c) :
    (ε * a + (1 - ε) * c) * (ε * b + (1 - ε) * d) = ε * (a * b) + (1 - ε) * (c * d) := by
  have r : ∀ x, ε * (ε * x) = ε * x := fun x => by rw [← mul_assoc, e]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_assoc, ← p.left_comm, ← q.left_comm, r]; abel
theorem aux_eq_lem_9016 {A : Type} [Ring A] {ε a : A} (e : ε * ε = ε) (p : Commute ε a) (b : A) :
    (ε * a + (1 - ε)) * (ε * b + (1 - ε)) = ε * (a * b) + (1 - ε) := by
  simpa only [mul_one] using aux_sym_161 (b := b) (d := 1) e p (Commute.one_right ε)
theorem aeval_eq_of_poly_lem_10 {F' : Type} [Field F'] (i : F →+* F') (A : aux_sym_5046 n F) (P : Polynomial F) :
    (Polynomial.aeval A P).map i = Polynomial.aeval (A.map i) (P.map i) :=
  Polynomial.map_aeval_eq_aeval_map (ψ := i.mapMatrix) (RingHom.ext fun x => Matrix.ext fun a b => by
    simp [algebraMap_matrix_apply, apply_ite i]) P A
theorem aux_mem_lem_1247 {F' : Type} [Field F'] (i : F →+* F') {A x : aux_sym_5046 n F} (h : x ∈ Algebra.adjoin F {A}) : x.map i ∈ Algebra.adjoin F' {A.map i} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h ⊢
  obtain ⟨P, rfl⟩ := h
  exact ⟨_, (aeval_eq_of_poly_lem_10 i A P).symm⟩
theorem eq_of_ring_hom_prime_lem_2 {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (A : aux_sym_5046 n ℚ) : (aux_sym_274 A).map i = aux_sym_9701 A := Matrix.ext fun _ _ => map_ratCast i _
variable {ε g : aux_sym_5046 n ℂ}
theorem aux_le_lem_3046 (g : aux_sym_5046 n ℂ) : aux_decl_579 g ≤ n := by
  classical
  rw [aux_decl_579, show spectrum ℂ g = ↑g.charpoly.roots.toFinset from Set.ext fun x => by
    simp [mem_spectrum_iff_isRoot_charpoly, g.charpoly_monic.ne_zero], Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by simp))
theorem aux_eq_lem_4211 (e : ε * ε = ε) (c : Commute ε g) (u : IsUnit g) (t : auxDef_6585 g) {m : ℕ} (o : 0 < m) :
    aux_decl_579 (ε * g ^ m + (1 - ε)) = aux_decl_579 (ε * g + (1 - ε)) := by
  have p : ∀ m : ℕ, ε * g ^ m + (1 - ε) = (ε * g + (1 - ε)) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m h => rw [pow_succ', pow_succ', ← h, aux_eq_lem_9016 e c]
  have s : ∀ μ ∈ spectrum ℂ (ε * g + (1 - ε)), ∃ z ∈ Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ g}, z.1 = μ := fun μ a => by
    obtain rfl | d := eq_or_ne μ 1
    · exact ⟨1, one_mem _, rfl⟩
    have : μ ∈ spectrum ℂ g := fun b => a <| by
      have k := (Algebra.commutes μ ε).symm
      have := aux_sym_161 (b := algebraMap ℂ _ μ - 1) (d := algebraMap ℂ _ μ - g) e (Commute.sub_right k c) (Commute.sub_right k (.one_right ε))
      rw [show ε * (algebraMap ℂ _ μ - g) + (1 - ε) * (algebraMap ℂ _ μ - 1) = algebraMap ℂ _ μ - (ε * g + (1 - ε)) by noncomm_ring,
        show algebraMap ℂ (aux_sym_5046 n ℂ) μ - 1 = algebraMap ℂ _ (μ - 1) by simp, Algebra.commutes (μ - 1), ← add_mul, add_sub_cancel, one_mul] at this
      have w := (isUnit_iff_isUnit_det _).1 (this ▸ IsUnit.mul b ((sub_ne_zero.2 d).isUnit.map _))
      rw [det_mul] at w
      exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left w)
    exact ⟨.mk0 μ (spectrum.ne_zero_of_mem_of_unit (a := u.unit) this), Subgroup.subset_closure this, rfl⟩
  rw [p, aux_decl_579, spectrum.map_pow_of_pos _ o]
  refine Set.InjOn.ncard_image fun μ a ν b h => ?_
  obtain ⟨⟨z, a', rfl⟩, w, b', rfl⟩ := And.intro (s μ a) (s ν b)
  exact congrArg Units.val (div_eq_one.1 (t _ (div_mem a' b') (isOfFinOrder_iff_pow_eq_one.2 ⟨m, o, by
    rw [div_pow, div_eq_one]; exact Units.ext h⟩)))
theorem eq_of_complex_lem_562 {W A B : aux_sym_5046 n ℂ} (u : IsUnit W) (c : Commute ε W) (h : W * A = B * W) : aux_decl_579 (ε * B + (1 - ε)) = aux_decl_579 (ε * A + (1 - ε)) := by
  obtain ⟨W, rfl⟩ := u
  rw [aux_decl_579, aux_decl_579, ← spectrum.units_conjugate (u := W) (a := ε * A + _), (W.mul_inv_eq_iff_eq_mul (c := ε * B + (1 - ε))).2]
  rw [mul_add, add_mul, mul_assoc, ← h, c.left_comm, mul_sub, sub_mul, c.eq, mul_one, one_mul]
open MvPolynomial in
theorem mvpoly_complex_ne_zero_lem_13 (h : mvpolyMatrixAevalDef) (ε : aux_sym_5046 n ℂ) : ∃ d, ∀ g : aux_sym_5046 n ℂ, ∃ Q : MvPolynomial (Fin n × Fin n) ℂ, Q.totalDegree ≤ d ∧
    eval (fun a => g a.1 a.2) Q ≠ 0 ∧ ∀ g' : aux_sym_5046 n ℂ, eval (fun a => g' a.1 a.2) Q ≠ 0 → aux_decl_579 (ε * g + (1 - ε)) ≤ aux_decl_579 (ε * g' + (1 - ε)) := by
  choose 𝒬 q using h n
  choose s s1 s2 using fun m => (Submodule.fg_span_iff_fg_span_finset_subset (𝒬 m)).1 (IsNoetherian.noetherian (Ideal.span (𝒬 m)))
  let f : MvPolynomial (Fin n × Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n × Fin n) ℂ :=
    aeval fun a => ∑ j, C (ε a.1 j) * X (j, a.2) + C ((1 - ε) a.1 a.2)
  have e : ∀ (g : aux_sym_5046 n ℂ) Q, eval (fun a => g a.1 a.2) (f Q) = aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q := fun g Q =>
    (comp_aeval_apply _ ((aeval fun a : _ × _ => g a.1 a.2).restrictScalars ℤ) Q).trans (by simp [mul_apply])
  refine ⟨(Finset.range n).sup fun m => (s m).sup fun Q => (f Q).totalDegree, fun g => ?_⟩
  obtain o | ⟨m, o⟩ := (aux_decl_579 (ε * g + (1 - ε))).eq_zero_or_eq_succ_pred.imp_right fun a => Exists.intro (p := fun m => _ = Nat.succ m) _ a
  · exact ⟨1, by simp, by simp, fun _ _ => o ▸ Nat.zero_le _⟩
  obtain ⟨Q, a, b⟩ : ∃ Q ∈ s m, aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q ≠ 0 := by
    by_contra! c
    exact absurd ((q m ℂ _).2 fun Q a => (Submodule.span_le (p := RingHom.ker (aeval _))).2 c ((s2 m).le (Submodule.subset_span a)))
      (not_le.2 (m.lt_succ_self.trans_eq o.symm))
  exact ⟨f Q, Finset.le_sup_of_le (Finset.mem_range.2 (o.ge.trans (aux_le_lem_3046 _))) (Finset.le_sup (f := fun Q => (f Q).totalDegree) a), e g Q ▸ b,
    fun g' c => o.le.trans (not_le.1 fun d => c ((e g' Q).trans ((q m ℂ _).1 d Q (s1 m a))))⟩
end
section
variable {D : AuxStruct54} {C : D.AuxNs171} {k : AuxStruct297} {y : aux_sym_3583 D.n ℝ} {R : AuxNs6127 C k y} {σ : aux_sym_2949 k} {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) {ε : aux_sym_5046 D.n ℂ}
theorem mem_of_log_lem (log : auxDef_13449) (h : σ ∈ K R (l ^ 2)) {a} (p : aux_sym_5128 D.L (R.ϱ l σ) a) : R.ϱ l σ ∈ Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] a} :=
  ((log _ _ l _ ⟨_, D.mem⟩ (aux_sym_5702 R l σ)).2 a p).2.2 fun a b => (norm_of_prime_lem_2 h a b).trans_lt (by
    rw [← Padic.norm_p]; exact pow_lt_self_of_lt_one₀ (aux_lem_9971 (Fact.out : l.Prime).pos) Padic.norm_p_lt_one one_lt_two)
theorem aux_sym_4626 (log : auxDef_13449) (h : σ ∈ K R (l ^ 2)) (e : AuxNs369 D ε) : Commute ε ((R.ϱ l σ).map i) :=
  (log _ _ l _ ⟨_, D.mem⟩ (aux_sym_5702 R l σ)).1.elim fun _ p =>
    Algebra.commute_of_mem_adjoin_singleton_of_commute (aux_mem_lem_1247 i (mem_of_log_lem log h p)) (by rw [aux_eq_lem_10227]; exact e.2.1 _)
theorem eq_of_log_lem_2 (aux_sym_4826 : auxDef_146) (log : auxDef_13449) (h : σ ∈ K R (l ^ 2)) (e : AuxNs369 D ε) {m : ℕ} (o : 0 < m) :
    aux_sym_8261 i ε (R.ϱ l (σ ^ m)) = aux_sym_8261 i ε (R.ϱ l σ) := by
  rw [aux_sym_8261, map_pow, Matrix.map_pow]
  exact aux_eq_lem_4211 e.1 (aux_sym_4626 i log h e) ((aux_sym_5702 R l σ).1.1.map i.mapMatrix) ((aux_sym_4826 _).1 l i _ (norm_of_prime_lem_2 h)) o
theorem aux_sym_8630 {W : aux_sym_5046 D.n ℚ_[l]} (h : aux_sym_9993 D W) : ∀ ω ∈ aux_sym_6671.W.auxDef_2239 D, Commute (aux_sym_9701 ω) (W.map i) := fun ω a => by
  rw [← eq_of_ring_hom_prime_lem_2 i]; exact Commute.map (h ω a).symm i.mapMatrix
theorem aux_lem_13550 (h_step_52353 : submoduleComplexFinsetDef_5) {W : aux_sym_5046 D.n ℚ_[l]} (h : aux_sym_9993 D W) (e : AuxNs369 D ε) : Commute ε (W.map i) := by
  obtain ⟨s, a, -, b, -⟩ := (h_step_52353 D).2
  exact Commute.span_left (by rintro _ ⟨ω, c, rfl⟩; exact aux_sym_8630 i h ω c) ε (b.le (Submodule.subset_span ((a ε).2 e)))
theorem aux_eq_lem_14260 (h_step_52353 : submoduleComplexFinsetDef_5) {W : aux_sym_5046 D.n ℚ_[l]} {δ : aux_sym_5046 D.n ℚ} {c e : ℕ} (u : aux_sym_5717 D.L W) (h : aux_sym_9993 D W) (p : W * aux_sym_274 δ ^ e = R.ϱ l σ ^ c * W)
    (q : AuxNs369 D ε) (j : ℕ) : aux_sym_8261 i ε (R.ϱ l (σ ^ (c * j))) = aux_decl_579 (ε * aux_sym_9701 δ ^ (e * j) + (1 - ε)) :=
  eq_of_complex_lem_562 (u.1.1.map i.mapMatrix) (aux_lem_13550 i h_step_52353 h q) (by
    rw [← eq_of_ring_hom_prime_lem_2 i, ← Matrix.map_pow, map_pow, pow_mul, pow_mul]; exact ((SemiconjBy.pow_right p j).map i.mapMatrix).eq)
end
theorem aux_sym_302 (aux_sym_3308 : mvpolyMatrixRingHomDef_6) (ne : mvpolyMatrixAevalDef) (aux_sym_4826 : auxDef_146) (log : auxDef_13449) (h_step_52353 : submoduleComplexFinsetDef_5) (D : AuxStruct54) (l : ℕ) [Fact l.Prime] : ∃ c : ℕ,
    ∀ {C : D.AuxNs171} {k y} (R : AuxNs6127 C k y) (i : ℚ_[l] →+* ℂ) (G G₂ : Subgroup (aux_sym_2949 k)), ∀ g₀ ∈ G, G ≤ K R (l ^ 2) → G₂ ≤ G →
      (∀ g ∈ G, ∀ x ∈ G₂, g * x * g⁻¹ ∈ G₂) → G₂.index ≠ 0 → ∃ g₁ ∈ G₂, ∃ N ≤ G₂, ∃ j, (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
        N.index ≤ c * G₂.index ∧ G₂ ⊓ K R (l ^ j) ≤ N ∧
        ∀ g ∈ N, ∀ ε, AuxNs369 D ε → ∀ τ ∈ K R (l ^ 2), aux_sym_8261 i ε (R.ϱ l τ) ≤ aux_sym_8261 i ε (R.ϱ l (g₀ * g₁ * g)) := by
  obtain ⟨s, a, -⟩ := (h_step_52353 D).2
  choose d Q aux_sym_1323 aux_sym_1492 aux_sym_4257 using mvpoly_complex_ne_zero_lem_13 (n := D.n) ne
  refine (aux_sym_3308 (Fin D.n) l (s.sup d) s.card).imp fun c h C k y R i G G₂ g₀ m p p' nm aux_sym_9982 => ?_
  have t : ∀ ε : s, ∃ g : G, ∀ τ ∈ K R (l ^ 2), aux_sym_8261 i ε (R.ϱ l τ) ≤ aux_sym_8261 i ε (R.ϱ l g) := fun ε => by
    obtain ⟨τ, u, v⟩ := aux_le_lem_8318 (S := K R (l ^ 2)) (fun τ => aux_sym_8261 i ε (R.ϱ l τ)) (fun _ => aux_le_lem_3046 _) ⟨1, one_mem _⟩
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero aux_sym_9982 τ
    exact ⟨⟨_, p' w⟩, fun τ' b => (v τ' b).trans (eq_of_log_lem_2 i aux_sym_4826 log u ((a ε).1 ε.2) o).ge⟩
  choose g t using t
  have : G₂.FiniteIndex := ⟨aux_sym_9982⟩
  obtain ⟨g₁, a1, N, e, a2, a3, -, aux_sym_6135, e0, aux_sym_1912, a7⟩ := h G ((R.ϱ l).comp G.subtype) i
    (fun j => Q (s.equivFin.symm j) ((R.ϱ l (g (s.equivFin.symm j))).map i)) (G₂.subgroupOf G) ⟨g₀, m⟩ (fun g => norm_of_prime_lem_2 (p g.2))
    ⟨fun x b g => nm g g.2 x b⟩ Subgroup.FiniteIndex.index_ne_zero fun j => ⟨(aux_sym_1323 _ _).trans (Finset.le_sup (s.equivFin.symm j).2), g (s.equivFin.symm j), aux_sym_1492 _ ((R.ϱ l (g (s.equivFin.symm j))).map i)⟩
  obtain ⟨j, w⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, a1, N.map G.subtype, ?_, j, ?_, ?_, fun x b => ⟨⟨x, p' b.1⟩, aux_sym_1912 _ b.1 fun u v => (norm_of_prime_lem_2 b.2 u v).trans_lt w, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact a3 b
  · rintro g b _ ⟨x, b', rfl⟩; exact ⟨_, a2.1 x b' ⟨g, b⟩, rfl⟩
  · rw [Subgroup.index_map_subtype, ← Subgroup.relIndex_mul_index a3, ← Subgroup.relIndex_mul_index p', mul_assoc]
    exact Nat.mul_le_mul_right _ aux_sym_6135
  · rintro _ ⟨x, b, rfl⟩ ε f τ u
    have := a7 x b (s.equivFin ⟨ε, (a ε).2 f⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact (t ⟨ε, (a ε).2 f⟩ τ u).trans (aux_sym_4257 ε ((R.ϱ l (g ⟨ε, (a ε).2 f⟩)).map i) ((R.ϱ l (g₀ * g₁ * x)).map i) this)
end aux_sym_6671.aux_sym_3065.B
