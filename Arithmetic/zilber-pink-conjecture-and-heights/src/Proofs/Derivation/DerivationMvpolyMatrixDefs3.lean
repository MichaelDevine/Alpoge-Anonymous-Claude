import Proofs.IntermediateField.IntermediateFieldMvpolyPoly170
import Proofs.MvPolynomial.MvpolyMatrixRingHomLe5

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.C.AuxNs5729
open MvPolynomial hiding funext
open Matrix hiding map
open AuxNs4961 Fintype
open AuxNs924 (aux_sym_8505 aux_lem_17504 aux_sym_738 aux_lem_863 sum_mem_of_card_lem_2 prod_lem_103 aux_sym_2248 mvpoly_lem_295 aux_sym_10128 sum_of_card_lem_2 prod_mem_lem_28 of_mvpoly_lem_49 card_le_of_mvpoly_lem_16 aux_le_lem_5528)
open K.R (aux_sym_4014)
open scoped Classical
variable {B B' K σ τ α κ : Type} [CommRing B] [CommRing B'] [CommRing K] [Fintype σ] [Fintype τ] [Fintype κ] {R i j k e : ℕ}

structure AuxNs862 (R : ℕ) (S : ℕ → B → Prop) : Prop where
  aux_sym_7269 : aux_sym_6058 R
  up : ∀ {i j a}, S i a → i ≤ j → S j a
  int : ∀ {j} {c : ℤ}, |c| ≤ A j R → S j c
  sum : ∀ {α : Type} {j} {s : Finset α} {f : α → B}, s.card ≤ A j R → (∀ a ∈ s, S j (f a)) → S (j + 1) (∑ a ∈ s, f a)
  prod : ∀ {α : Type} {j} {s : Finset α} {f : α → B}, s.card ≤ A j R → (∀ a ∈ s, S j (f a)) → S (j + 1) (∏ a ∈ s, f a)
theorem aux_lem_2286 (b : aux_sym_6058 R) : AuxNs862 R fun j (z : K) => aux_sym_1701 (A j R) z :=
  ⟨b, fun h l => aux_sym_8505 h (aux_le_lem_8047 l), fun h => aux_lem_17504 h (aux_sym_2745 b (by decide)), fun c h => aux_sym_8505 (sum_mem_of_card_lem_2 c h) (aux_sym_8837.aux_sym_2443 b),
    fun c h => aux_sym_8505 (prod_lem_103 c h) (aux_sym_8837.aux_sym_2443 b)⟩
theorem mvpoly_of_card_lem_2 (b : aux_sym_6058 R) (n : card σ ≤ R) : AuxNs862 R fun j (P : MvPolynomial σ K) => AuxNs30 (A j R) P :=
  ⟨b, fun h l => aux_sym_2248 h (aux_le_lem_8047 l), fun h => (congrArg (AuxNs30 _) (map_intCast (C : K →+* MvPolynomial σ K) _)).mp (mvpoly_lem_295 ((aux_lem_2286 b).int h)),
    fun c h => aux_sym_2248 (sum_of_card_lem_2 c h) (aux_sym_8837.aux_sym_2443 b), fun c h => aux_sym_2248 (prod_mem_lem_28 (aux_sym_151 n) c h) (aux_sym_8837.aux_sym_2443 b)⟩
namespace AuxNs862
variable {S : ℕ → B → Prop} (c : AuxNs862 R S) {x y : B}
include c
theorem map (φ : B →+* B') : AuxNs862 R fun j b => ∃ a, S j a ∧ b = φ a :=
  ⟨c.aux_sym_7269, fun h l => h.imp fun _ u => ⟨c.up u.1 l, u.2⟩, fun h => ⟨_, c.int h, (map_intCast φ _).symm⟩, fun n h => by
    choose! g p q using h
    exact ⟨_, c.sum n p, (Finset.sum_congr rfl q).trans (map_sum φ _ _).symm⟩, fun n h => by
    choose! g p q using h
    exact ⟨_, c.prod n p, (Finset.prod_congr rfl q).trans (map_prod φ _ _).symm⟩⟩
theorem aux_sym_254 (φ : B' →+* B) : AuxNs862 R fun j b => S j (φ b) :=
  ⟨c.aux_sym_7269, c.up, fun h => by rw [map_intCast]; exact c.int h, fun n h => by rw [map_sum]; exact c.sum n h,
    fun n h => by rw [map_prod]; exact c.prod n h⟩
theorem le (h : S i x) (l : i ≤ j := by omega) : S j x := c.up h l
theorem aux_sym_178 {z : ℤ} (h : |z| ≤ 1) : S j z := c.int (h.trans (Nat.one_le_cast.2 (aux_sym_2745 c.aux_sym_7269 (by decide))))
theorem aux_sym_2814 (h : x = 0 ∨ x = 1 ∨ x = -1) : S j x := by
  obtain rfl | rfl | rfl := h
  exacts [by simpa using c.aux_sym_178 (z := 0) (by simp), by simpa using c.aux_sym_178 (z := 1) (by simp), by simpa using c.aux_sym_178 (z := -1) (by simp)]
theorem aux_sym_5526 (n : card τ ≤ R) {f : τ → B} (h : ∀ a, S j (f a)) : S (j + 1) (∑ a, f a) := c.sum (aux_sym_151 n) fun a _ => h a
theorem prod_lem_85 (n : card τ ≤ R) {f : τ → B} (h : ∀ a, S j (f a)) : S (j + 1) (∏ a, f a) := c.prod (aux_sym_151 n) fun a _ => h a
theorem add (h : S j x) (h' : S j y) : S (j + 1) (x + y) := by
  simpa using c.aux_sym_5526 (f := ![x, y]) (le_trans (by decide) c.aux_sym_7269) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem mul (h : S j x) (h' : S j y) : S (j + 1) (x * y) := by
  simpa using c.prod_lem_85 (f := ![x, y]) (le_trans (by decide) c.aux_sym_7269) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem pow (h : S j x) (l : e ≤ A j R) : S (j + 1) (x ^ e) := by
  simpa using c.prod ((Finset.card_range e).trans_le l) fun _ _ => h
theorem aux_sym_60 (h : S j x) (h' : S j y) : S (j + 2) (x - y) := by
  simpa [sub_eq_add_neg] using c.add (c.le h) (c.mul (c.aux_sym_2814 (.inr (.inr rfl))) h')
theorem aux_decl_262 (n : card τ ≤ R) {f g : τ → B} (h : ∀ a, S j (f a)) (h' : ∀ a, S j (g a)) : S (j + 2) (∑ a, f a * g a) :=
  c.aux_sym_5526 n fun a => c.mul (h a) (h' a)
theorem det [DecidableEq τ] (n : card τ ≤ R) {M : Matrix τ τ B} (h : ∀ a b, S j (M a b)) : S (j + 3) M.det := by
  rw [det_apply']
  exact c.sum (card_perm.trans_le (aux_sym_3081 c.aux_sym_7269 (aux_sym_151 n))) fun s _ => c.mul (c.aux_sym_178 (Int.isUnit_iff_abs_eq.1 (Units.isUnit _)).le)
    (c.prod_lem_85 n fun _ => h _ _)
theorem aux_decl_76 [DecidableEq τ] (n : card τ ≤ R) {M : Matrix τ τ B} (h : ∀ a b, S j (M a b)) (a b) : S (j + 3) (M.adjugate a b) := by
  rw [adjugate_apply]
  refine c.det n fun p q => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [c.aux_sym_2814 (.inr (.inl rfl)), c.aux_sym_2814 (.inl rfl), h p q]
theorem ev (n : card τ ≤ R) {f : K →+* B} {g : τ → B} {P : MvPolynomial τ K} (d : P.totalDegree ≤ A j R)
    (h : ∀ m, S j (f (P.coeff m))) (h' : ∀ t, S j (g t)) : S (j + 4) (eval₂ f g P) := by
  rw [eval₂_eq']
  exact c.sum (AuxNs4961.up ((card_le_of_mvpoly_lem_16 (aux_sym_151 n) d).trans (aux_sym_8837.aux_sym_2443 (k := 1) c.aux_sym_7269)) (by omega)) fun m a =>
    c.mul (c.le (h m)) (c.prod_lem_85 n fun t => c.pow (h' t) (aux_le_lem_5528 d a t))
end AuxNs862

def aux_sym_3623 (R : ℕ) (c : K →+* B) (ρ : σ → B) (j : ℕ) (f : B) : Prop := ∃ P, AuxNs30 (A j R) P ∧ f = eval₂Hom c ρ P
section
variable {c : K →+* B} {ρ : σ → B} {f : B} (b : aux_sym_6058 R)
omit [Fintype σ] in
theorem aux_lem_25771 {z : K} (h : aux_sym_1701 (A j R) z) : aux_sym_3623 R c ρ j (c z) := ⟨_, mvpoly_lem_295 h, (eval₂Hom_C _ _ _).symm⟩
omit [Fintype σ] [Fintype τ] in
theorem of_ring_hom_lem_232 {ρ' : τ → B'} (φ : B →+* B') {s : σ → τ} (i : Function.Injective s) (u : ∀ t, ρ' (s t) = φ (ρ t)) (h : aux_sym_3623 R c ρ j f) :
    aux_sym_3623 R (φ.comp c) ρ' j (φ f) :=
  let ⟨P, p, q⟩ := h
  ⟨_, of_mvpoly_lem_49 i p, by rw [q, eval₂Hom_rename, map_eval₂Hom]; exact congrArg (eval₂Hom _ · P) (funext u).symm⟩
theorem aux_decl_49 (d : Derivation ℤ B B) (z : ∀ a, d (c a) = 0) (P : MvPolynomial σ K) :
    d (eval₂Hom c ρ P) = ∑ i, eval₂Hom c ρ (pderiv i P) * d (ρ i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [z]
  | add p q u v => simp only [map_add, u, v, add_mul, Finset.sum_add_distrib]
  | mul_X p s u =>
    simp only [map_mul, eval₂Hom_X', Derivation.leibniz, u, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib, pderiv_X,
      Pi.single_apply, apply_ite (eval₂Hom c ρ), map_one, map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
theorem mvpoly_eval_le_of_matrix_lem (φ : K →+* B) (g : Matrix τ σ B) (Q : MvPolynomial τ K) :
    (eval₂ (C.comp φ) (g.map C *ᵥ X) Q).totalDegree ≤ Q.totalDegree := by
  rw [eval₂_eq']
  refine totalDegree_finsetSum_le fun m a => (IsHomogeneous.C_mul (IsHomogeneous.prod _ _ _ fun t _ => IsHomogeneous.pow
    (IsHomogeneous.sum _ _ _ fun s _ => isHomogeneous_C_mul_X (g t s) s) (m t)) _).totalDegree_le.trans (le_of_eq_of_le ?_ (le_totalDegree a))
  simp [Finsupp.sum_fintype]
include b
omit [Fintype σ] in
theorem aux_lem_29676 (t : σ) : aux_sym_3623 R c ρ j (ρ t) := ⟨_, aux_sym_10128 (aux_sym_2745 b (by decide)) t, (eval₂Hom_X' _ _ _).symm⟩
theorem of_card_lem_23 (n : card σ ≤ R) : AuxNs862 R (aux_sym_3623 R c ρ) := (mvpoly_of_card_lem_2 b n).map _
omit [Fintype σ] in
theorem mvpoly_lem_48 {P : MvPolynomial σ K} (h : AuxNs30 (A j R) P) (t : σ) : AuxNs30 (A (j + 1) R) (pderiv t P) := by
  have s : ∀ m, (pderiv t P).coeff m ≠ 0 → m + Finsupp.single t 1 ∈ P.support := fun m a =>
    mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv P m ▸ a))
  refine ⟨Finset.sup_le fun m a => le_trans ?_ ((le_totalDegree (s m (mem_support_iff.1 a))).trans (AuxNs4961.up h.1 (by omega))), fun m => ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
    exact Nat.le_add_right _ _
  by_cases a : (pderiv t P).coeff m = 0
  · exact (aux_lem_2286 b).aux_sym_2814 (.inl a)
  have := aux_le_lem_5528 h.1 (s m a) t
  rw [coeff_pderiv]
  simpa using (aux_lem_2286 b).mul (h.2 _) ((aux_lem_2286 b).int (c := (m t + 1 : ℕ)) ((Nat.abs_cast _).trans_le (Nat.cast_le.2 (by simpa using this))))
theorem of_derivation_card_lem_3 (n : card σ ≤ R) {S : ℕ → B → Prop} (k : AuxNs862 R S) (l : ∀ j f, aux_sym_3623 R c ρ j f → S j f) (d : Derivation ℤ B B)
    (z : ∀ a, d (c a) = 0) (u : ∀ t, S j (d (ρ t))) (h : aux_sym_3623 R c ρ j f) : S (j + 3) (d f) := by
  obtain ⟨P, p, rfl⟩ := h
  rw [aux_decl_49 d z]
  exact k.aux_decl_262 n (fun t => l _ _ ⟨_, mvpoly_lem_48 b p t, rfl⟩) fun t => k.le (u t)
theorem coeff_eval_of_mvpoly_lem (n : card (τ ⊕ σ) ≤ R) {g : Matrix τ τ B} {Q : MvPolynomial τ B} (d : Q.totalDegree ≤ R) (h : ∀ m, aux_sym_3623 R c ρ j (Q.coeff m))
    (u : ∀ s t, aux_sym_3623 R c ρ j (g s t)) (m) : aux_sym_3623 R c ρ (j + 11) ((eval₂ (C.comp (.id B)) (g.map C *ᵥ X) Q).coeff m) := by
  have n1 : card τ ≤ R := (Fintype.card_le_of_injective _ Sum.inl_injective).trans n
  have aux_sym_6544 : card σ ≤ R := (Fintype.card_le_of_injective _ Sum.inr_injective).trans n
  have k := of_card_lem_23 (c := (C (σ := τ)).comp c) (ρ := Sum.elim X fun t => C (ρ t)) b n
  have l := fun f => of_ring_hom_lem_232 (R := R) (j := j) (c := c) (f := f) (ρ' := Sum.elim (X (σ := τ)) fun t => C (ρ t)) C Sum.inr_injective fun _ => rfl
  obtain ⟨P, p, w⟩ := k.ev (f := C.comp (.id B)) (g := g.map C *ᵥ X) n1 (aux_sym_151 d) (fun m => k.le (l _ (h m))) fun s =>
    k.aux_decl_262 n1 (fun t => l _ (u s t)) fun t => aux_lem_29676 b (Sum.inl t)
  have q := of_card_lem_23 (c := c) (ρ := ρ) b aux_sym_6544
  rw [w, coe_eval₂Hom, eval₂_eq', coeff_sum]
  refine q.sum (AuxNs4961.up ((card_le_of_mvpoly_lem_16 (aux_sym_151 n) p.1).trans (aux_sym_8837.aux_sym_2443 (k := 1) b)) (by omega)) fun a v => ?_
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, RingHom.comp_apply, ← map_pow, ← map_prod, mul_comm _ (C _), coeff_C_mul]
  refine q.mul (q.le (aux_lem_25771 (p.2 a))) (q.mul (q.prod_lem_85 aux_sym_6544 fun t => q.pow (aux_lem_29676 b t) (aux_le_lem_5528 p.1 v _)) (q.aux_sym_2814 ?_))
  rw [show ∏ t, X t ^ a (.inl t) = monomial (Finsupp.equivFunOnFinite.symm fun t => a (.inl t)) (1 : B) by
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_one, one_mul]; rfl, coeff_monomial]
  split_ifs <;> simp
end

theorem aeval_eq_zero_of_mvpoly_complex_lem_9 {w w' : auxDef_12410.W} {a a' : σ → ℂ} (h : Eqv auxDef_12410 R w a w' a') {P : MvPolynomial σ aux_sym_4014} (p : AuxNs30 R P) (z : aeval a P = 0) :
    aeval a' P = 0 :=
  let ⟨Q, q, u⟩ := K.R.complex_aeval_of_mvpoly_lem_3 p ()
  (u a').trans (((h Q (C 0) q (mvpoly_lem_295 (aux_sym_738 (aux_lem_863 (p.2 0))))).1 (((u a).symm.trans z).trans (eval_C _).symm)).trans (eval_C _))
theorem of_ring_hom_complex_lem_18 {w w' : auxDef_12410.W} {a a' : σ → ℂ} (h : Eqv auxDef_12410 R w a w' a') (g : ℂ ≃+* ℂ) {s : τ → σ} (i : Function.Injective s) (l : k ≤ R) :
    Eqv auxDef_12410 k w (g ∘ a ∘ s) w' (g ∘ a' ∘ s) := fun P Q p q => by
  have e : ∀ (a : σ → ℂ) (P : MvPolynomial (τ × Unit) ℂ), ev (K := ℂ) (g ∘ a ∘ s) P =
      g (ev (K := ℂ) a (rename (Prod.map s id) (map g.symm.toRingHom P))) := fun a P => by
    refine Eq.symm ((congrArg g ((eval_rename _ _ _).trans (eval_map _ _ _))).trans ((eval₂_comp_left g.toRingHom _ _ P).trans ?_))
    rw [g.toRingHom_comp_symm_toRingHom]; rfl
  have u : ∀ P : MvPolynomial (τ × Unit) ℂ, AuxNs30 k P → AuxNs30 R (rename (Prod.map s id) (map g.symm.toRingHom P)) := fun P p =>
    of_mvpoly_lem_49 (i.prodMap Function.injective_id) (aux_sym_2248 ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun m =>
      (congrArg (aux_sym_1701 k) (coeff_map _ P m)).mpr (K.AuxNs6209.aux_sym_2284 _ (p.2 m))⟩ l)
  exact (show _ = _ ↔ _ by rw [e, e, g.injective.eq_iff]; rfl).trans ((h _ _ (u P p) (u Q q)).trans
    (show _ ↔ _ = _ by rw [e, e, g.injective.eq_iff]; rfl))
theorem sum_eq_of_submodule_card_lem (b : aux_sym_6058 R) (n : card τ ≤ R) {v : κ → τ → aux_sym_4014} {w : τ → aux_sym_4014} (h : ∀ t i, aux_sym_1701 R (v t i)) (h' : ∀ i, aux_sym_1701 R (w i))
    (s : w ∈ Submodule.span aux_sym_4014 (Set.range v)) : ∃ y : κ → aux_sym_4014, (∀ t, aux_sym_1701 (A 9 R) (y t)) ∧ ∑ t, y t • v t = w := by
  obtain ⟨β, r, aux_sym_4077, u, l⟩ := exists_linearIndependent' aux_sym_4014 v
  have := Fintype.ofInjective r aux_sym_4077
  have m : card β ≤ R := (l.fintype_card_le_finrank.trans_eq (Module.finrank_fintype_fun_eq_card aux_sym_4014)).trans n
  obtain ⟨x, z⟩ := (Submodule.mem_span_range_iff_exists_fun aux_sym_4014).1 (u.ge s)
  have q : ∀ (y : β → aux_sym_4014) i, aeval (fun t => algebraMap aux_sym_4014 ℂ (y t)) (∑ t, X t * C (v (r t) i) - C (w i)) = 0 ↔ ∑ t, y t * v (r t) i = w i :=
    fun y i => by simp only [map_sub, map_sum, map_mul, aeval_X, aeval_C, sub_eq_zero, ← (algebraMap aux_sym_4014 ℂ).injective.eq_iff]
  have c := mvpoly_of_card_lem_2 (K := aux_sym_4014) b m
  obtain ⟨y, aux_sym_2778, y2⟩ := (K.R.aux_lem_5139 b (K.R.complex_le_of_card_lem m) (j := 4) (S := fun y : β → ℂ => ∀ i, aeval y (∑ t, X t * C (v (r t) i) - C (w i)) = 0)
    (fun _ _ _ _ a p i => aeval_eq_zero_of_mvpoly_complex_lem_9 a (c.aux_sym_60 (c.aux_decl_262 (j := 0) m (aux_sym_10128 (aux_lem_863 (h' i))) fun t => mvpoly_lem_295 (h _ i)) (c.le (i := 0) (mvpoly_lem_295 (h' i)))) (p i))
    fun i => (q x i).2 (by simpa using congrFun z i)).1
  let y' : β → aux_sym_4014 := fun t => ⟨y t, K.R.aux_mem_lem_1340 (y2 (t, ()))⟩
  refine ⟨Function.extend r y' 0, fun t => ?_, (sum_of_injective r aux_sym_4077 (fun t => y' t • v (r t)) _ (fun t a => by
    rw [Function.extend_apply' _ _ _ a, Pi.zero_apply, zero_smul]) fun t => by rw [aux_sym_4077.extend_apply]).symm.trans
      (funext fun i => by simpa using (q y' i).1 (aux_sym_2778 i))⟩
  by_cases a : ∃ s, r s = t
  · obtain ⟨s, rfl⟩ := a
    rw [aux_sym_4077.extend_apply]
    simpa using ((K.R.aux_lem_29793 (σ := Unit) (Q := C (y' s))).1 (by rw [map_C]; exact mvpoly_lem_295 (y2 (s, ())))).2 0
  · exact (aux_lem_2286 b).aux_sym_2814 (.inl (Function.extend_apply' _ _ _ a))
section
variable {E : Type} [Field E]
theorem mvpoly_aeval_le_of_card_lem {L : Type} [Field L] [Algebra E L] (x : σ → L) {b : MvPolynomial σ E} (z : aeval x b ≠ 0) (n : Fintype.card σ ≤ R) (d : b.totalDegree ≤ R)
    {y : MvPolynomial (Option σ) E} (h : y.totalDegree ≤ k) : ∃ c : MvPolynomial σ E, c.totalDegree ≤ R * k + R * k ∧
      aeval x c = aeval x b ^ k * aeval (fun o => o.elim (aeval x b)⁻¹ x) y := by
  have l : ∀ m ∈ y.support, ∀ i, m i ≤ k := fun m q i => (monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans h)
  refine ⟨∑ m ∈ y.support, y.coeff m • ((∏ i, X i ^ m (some i)) * b ^ (k - m none)), totalDegree_finsetSum_le fun m q => (totalDegree_smul_le _ _).trans
    ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ k fun i _ => by
      simpa using l m q _).trans (Nat.mul_le_mul_right k n))) ((totalDegree_pow _ _).trans (mul_comm R k ▸ Nat.mul_le_mul (Nat.sub_le _ _) d)))), ?_⟩
  rw [aeval_def _ y, eval₂_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  simp only [map_smul, map_mul, map_prod, map_pow, aeval_X, Fintype.prod_option, Option.elim, pow_sub₀ _ z (l m q none), inv_pow]
  rw [Algebra.smul_def]; ring
theorem mvpoly_sum_le_of_matrix_lem (n : Fintype.card σ ≤ R) {f : κ → MvPolynomial σ E} {b : MvPolynomial σ E} (z : b ≠ 0) (h : ∀ i, (f i).totalDegree ≤ R)
    (h' : b.totalDegree ≤ R) {e : ℕ} {c : κ → MvPolynomial σ E} (w : ∑ i, c i * f i = b ^ e)
    (H : ∀ M : Matrix Unit (Option κ) (MvPolynomial (Option σ) E), (∀ i j, (M i j).totalDegree ≤ R + 1) → ∀ x, M *ᵥ x = 1 →
      ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ k) :
    ∃ c : κ → MvPolynomial σ E, (∀ i, (c i).totalDegree ≤ R * k + R * k) ∧ b ^ k = ∑ i, c i * f i := by
  obtain ⟨g, u⟩ := one_sub_dvd_one_sub_pow (X none * rename some b) e
  let M : Matrix Unit (Option κ) _ := of fun _ i => i.elim (1 - X none * rename some b) fun i => rename some (f i)
  have s : M *ᵥ (fun i => i.elim g fun i => X none ^ e * rename some (c i)) = 1 := funext fun _ => by
    have := congrArg (X none ^ e * rename some ·) w
    simp [M, mulVec, dotProduct, ← u, mul_pow, Finset.mul_sum] at this ⊢
    rw [← this, sub_add, sub_eq_self, sub_eq_zero]; exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨y, aux_sym_2778, y2⟩ := H M (by
    rintro _ (_ | i)
    · exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ((add_le_add (totalDegree_X _).le
        ((totalDegree_rename_le _ _).trans h')).trans_eq (add_comm _ _))))
    · exact (totalDegree_rename_le _ _).trans ((h i).trans R.le_succ)) _ s
  let x (i : σ) := algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (X i)
  have aux_sym_6817 : Function.Injective (aeval x : MvPolynomial σ E →ₐ[E] _) := by
    rw [show (aeval x : MvPolynomial σ E →ₐ[E] _) = IsScalarTower.toAlgHom E _ _ from algHom_ext fun i => aeval_X x i]
    exact IsFractionRing.injective _ _
  clear_value x
  have x0 := (map_ne_zero_iff _ aux_sym_6817).2 z
  choose c c1 c2 using fun i => mvpoly_aeval_le_of_card_lem x x0 n h' (y2 (some i))
  refine ⟨c, c1, aux_sym_6817 ?_⟩
  have := congrArg (aeval fun o : Option σ => o.elim (aeval x b)⁻¹ x) (congrFun (aux_sym_2778.trans s) ())
  simp only [M, mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim_none, Option.elim_some, map_add, map_sum, map_mul, map_sub, map_one,
    aeval_X, aeval_rename, Function.comp_def, inv_mul_cancel₀ x0, sub_self, zero_mul, zero_add, Pi.one_apply] at this
  rw [map_pow, map_sum, ← mul_one (_ ^ k), ← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, c2]; ring
end
theorem aux_sym_1914 (b : aux_sym_6058 R) (n : card σ ≤ R) {f c : κ → MvPolynomial σ aux_sym_4014} {g : MvPolynomial σ aux_sym_4014} (z : g ≠ 0) (h : ∀ i, AuxNs30 R (f i)) (h' : AuxNs30 R g)
    (w : ∑ i, c i * f i = g ^ e) : ∃ (e : ℕ) (c : κ → MvPolynomial σ aux_sym_4014), (∀ i, AuxNs30 (A 15 R) (c i)) ∧ g ^ e = ∑ i, c i * f i := by
  have o : ∀ {j}, 1 ≤ A j R := aux_sym_2745 b (by norm_num)
  have r : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl o
  obtain ⟨c, c1, c2⟩ := mvpoly_sum_le_of_matrix_lem (k := A 2 R) n z (fun i => (h i).1) h'.1 w fun M d x s =>
    ((aux_sym_9913.mvpoly_submodule_eq_zero_of_matrix_lem_2 (M := M) (b := A 2 R) (aux_sym_2745 b (j := 1) (by norm_num)) (card_option.trans_le ((Nat.succ_le_succ n).trans r))
      (aux_sym_9913.of_matrix_card_lem_2 (card_unit.trans_le o) _) (fun i j => (d i j).trans r) ((ack_mono_left _ (by norm_num : 5 ≤ 6)).trans_eq aux_eq_lem_3028.symm)).2 x 0
        fun i => by rw [s]; simp).imp fun y a => ⟨a.1, fun j => (a.2 j).trans_eq (mul_one _)⟩
  have u : R * A 2 R ≤ A 3 R := aux_sym_255 b (aux_sym_151 le_rfl) le_rfl
  have p := mvpoly_of_card_lem_2 (K := aux_sym_4014) b n
  have d : ∀ i (m : (c i).support) (y : aux_sym_4014), (monomial m.1 y).totalDegree ≤ A 4 R := fun i m y =>
    (totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans ((c1 i).trans (ad b u u)))
  let v := fun t : Σ i, (c i).support => monomial t.2.1 1 * f t.1
  have v1 : ∀ t, AuxNs30 (A 5 R) (v t) := fun t => p.mul ⟨d _ _ _, AuxNs924.coeff_lem_53 ((aux_lem_2286 b).aux_sym_2814 (.inr (.inl rfl))) _⟩ (p.le (i := 0) (h _))
  have v2 : ∀ y : _ → aux_sym_4014, ∑ t, y t • v t = ∑ i, (∑ m : (c i).support, monomial m.1 (y ⟨i, m⟩)) * f i := fun y => by
    simp only [v, Fintype.sum_sigma, Finset.sum_mul, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  have g1 : AuxNs30 (A 5 R) (g ^ A 2 R) := p.le (p.pow (p.le (i := 0) h') le_rfl)
  let L : MvPolynomial σ aux_sym_4014 →ₗ[aux_sym_4014] (σ → Fin (A 5 R + 1)) → aux_sym_4014 := .pi fun μ => lcoeff aux_sym_4014 (Finsupp.equivFunOnFinite.symm fun i => μ i)
  obtain ⟨y, aux_sym_2778, y2⟩ := sum_eq_of_submodule_card_lem (v := fun t => L (v t)) (w := L (g ^ A 2 R)) (aux_sym_7269 (j := 6) b) ((AuxNs924.card_le_lem_15 (aux_sym_151 n)).trans (aux_sym_8837.aux_sym_2443 (k := 1) b))
    (fun t _ => (p.le (v1 t)).2 _) (fun _ => (p.le g1).2 _) ((Submodule.mem_span_range_iff_exists_fun aux_sym_4014).2
      ⟨fun t => (c t.1).coeff t.2, by
        simp only [← map_smul, ← map_sum, v2, c2]
        exact congrArg L (Finset.sum_congr rfl fun i _ => congrArg (· * _) ((c i).as_sum.trans (Finset.sum_coe_sort _ _).symm).symm)⟩)
  rw [aux_eq_lem_6854] at aux_sym_2778
  refine ⟨A 2 R, fun i => ∑ m : (c i).support, monomial m.1 (y ⟨i, m⟩), fun i => ⟨totalDegree_finsetSum_le fun m _ => AuxNs4961.up (d _ _ _), fun m => ?_⟩, Eq.trans (sub_eq_zero.1
    (by_contra fun x => ?_)) (v2 y)⟩
  · simp only [coeff_sum, coeff_monomial]
    by_cases a : m ∈ (c i).support
    · rw [Finset.sum_eq_single ⟨m, a⟩ (fun β _ v => if_neg fun x => v (Subtype.ext x)) (by simp), if_pos rfl]
      exact aux_sym_2778 _
    · exact (aux_lem_2286 b).aux_sym_2814 (.inl (Finset.sum_eq_zero fun β _ => if_neg fun x : β.1 = m => a (x ▸ β.2)))
  · obtain ⟨m, a⟩ := support_nonempty.2 x
    have t := aux_le_lem_5528 ((totalDegree_sub _ _).trans (max_le g1.1 (totalDegree_finsetSum_le fun t _ =>
      (totalDegree_smul_le _ _).trans (v1 t).1))) a
    have := congrFun (show L (g ^ A 2 R - ∑ t, y t • v t) = 0 by simp only [map_sub, map_sum, map_smul, y2, sub_self])
      fun i => ⟨m i, Nat.lt_succ_of_le (t i)⟩
    exact mem_support_iff.1 a (by simpa only [L, LinearMap.pi_apply, lcoeff_apply, Finsupp.equivFunOnFinite_symm_coe, Pi.zero_apply] using this)

end aux_sym_4729.C.AuxNs5729
