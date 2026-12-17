import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.K.P
open MvPolynomial Finset AuxNs924 Complex
attribute [local irreducible] aux_sym_9569

section
variable {K α β γ ι : Type} [Field K] [AuxNs165 K α] [AuxNs165 K β] [AuxNs165 K γ] {R R' : ℕ} {f : α → β} {T : aux_sym_4578 K} {t : Finset ι}
theorem mono (h : aux_sym_7951 K R f) (l : R ≤ R') : aux_sym_7951 K R' f := fun j => (h j).imp fun _ k => ⟨aux_sym_2248 k.1 l, k.2⟩
theorem aux_sym_3812 {w w'} {a a' : α} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' :=
  fun P Q p q => h P Q (aux_sym_2248 p l) (aux_sym_2248 q l)
theorem aux_lem_7241 {w w'} {a a' : α} (h : Eqv T R w a w' a') : Eqv T R w' a' w a := fun P Q p q => (h P Q p q).symm
theorem aux_lem_13039 {S : T.W → α → Prop} (h : auxDef_1846 T R S) (l : R ≤ R') : auxDef_1846 T R' S := fun _ _ _ _ e => h _ _ _ _ (aux_sym_3812 e l)
theorem co (h : aux_sym_7951 K R f) (j) : aux_sym_7951 K R fun a => AuxNs165.e (K := K) (f a) j := fun _ => h j
theorem aux_lem_26712 (h : ∀ j, aux_sym_7951 K R fun a => AuxNs165.e (K := K) (f a) j) : aux_sym_7951 K R f := fun j => h j ()
theorem aux_lem_13574 (l : 1 ≤ R) : aux_sym_7951 K R fun a : α => a := fun j => ⟨X j, aux_sym_10128 l j, fun _ => (eval_X _).symm⟩
theorem aux_sym_2745 {b : β} (h : auxDef_6426 K R b) : aux_sym_7951 K R fun _ : α => b := fun j => ⟨C _, mvpoly_lem_295 (h j), fun _ => (eval_C _).symm⟩
theorem rel {f g : α → K} (h : aux_sym_7951 K R f) (k : aux_sym_7951 K R g) : auxDef_1846 T R fun w a => T.r w (f a) (g a) := fun w a w' a' e r => by
  obtain ⟨⟨P, p, h⟩, Q, q, k⟩ := h (), k ()
  exact (congrArg₂ _ (h a') (k a')).mpr ((e P Q p q).1 ((congrArg₂ _ (h a) (k a)).mp r))
theorem aux_sym_39 {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, aux_sym_7951 K R (f i)) : aux_sym_7951 K (aux_sym_9569^[4] R) fun a => ∑ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, sum_of_card_lem_2 c p, fun a => (sum_congr rfl fun i m => e i m a).trans (map_sum (eval _) _ _).symm⟩
variable (n : aux_decl_368 K α ≤ R)
include n
theorem aux_decl_100 {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, aux_sym_7951 K R (f i)) : aux_sym_7951 K (aux_sym_9569^[8] R) fun a => ∏ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, prod_mem_lem_28 n c p, fun a => (prod_congr rfl fun i m => e i m a).trans (map_prod (eval _) _ _).symm⟩
variable (n' : aux_decl_368 K β ≤ R) (l : 2 ≤ R) (h : aux_sym_7951 K R f)
include n' l h
theorem aux_decl_5 : ∃ φ : MvPolynomial (AuxNs165.ι K β) K → MvPolynomial (AuxNs165.ι K α) K, ∀ P, (AuxNs30 R P → AuxNs30 (aux_sym_9569^[28] R) (φ P)) ∧
    ∀ a, ev (f a) P = ev a (φ P) := by
  choose P p e using h
  exact ⟨bind₁ P, fun Q => ⟨of_mvpoly_card_lem_2 n n' l p, fun a => (congrArg (eval · Q) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm⟩⟩
theorem comp {g : β → γ} (k : aux_sym_7951 K R g) : aux_sym_7951 K (aux_sym_9569^[28] R) fun a => g (f a) := fun j =>
  let ⟨_, u⟩ := aux_decl_5 n n' l h; let ⟨P, p, e⟩ := k j; ⟨_, (u P).1 p, fun a => (e _).trans ((u P).2 a)⟩
theorem aux_lem_12417 {S : T.W → β → Prop} (k : auxDef_1846 T R S) : auxDef_1846 T (aux_sym_9569^[28] R) fun w a => S w (f a) := fun w a w' a' e =>
  let ⟨_, u⟩ := aux_decl_5 n n' l h
  k _ _ _ _ fun P Q p q => by simpa only [(u _).2] using e _ _ ((u P).1 p) ((u Q).1 q)
end
theorem aux_sym_105 {R : ℕ} (b : aux_sym_6058 R) {k : ℕ} (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem aux_sym_5331 (K : Type) [Field K] : auxDef_4762 K := fun α β _ _ _ b n n' => ⟨aux_lem_13574 (aux_sym_105 b), fun j => aux_lem_13574 (K := K) (α := α × β) (aux_sym_105 b) (Sum.inl j),
  fun j => aux_lem_13574 (K := K) (α := α × β) (aux_sym_105 b) (Sum.inr j),
  fun _ => aux_sym_2745, fun _ _ _ _ h k => mono (comp n n' (aux_sym_105 b) h k) (aux_le_lem_5047 b), fun _ _ _ c h => ⟨mono (aux_sym_39 c h) (aux_le_lem_5047 b),
    mono (aux_decl_100 n c h) (aux_le_lem_5047 b)⟩, fun _ _ _ h k => aux_lem_13039 (aux_lem_12417 n n' (aux_sym_105 b) h k) (aux_le_lem_5047 b)⟩

theorem aux_sym_2284 {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) {R : ℕ} {z : K} (h : aux_sym_1701 R z) : aux_sym_1701 R (φ z) :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).trans (by rw [k.2.2.2, map_zero])⟩
theorem aux_sym_7484 {K L : Type} [Field K] [CommRing L] [Nontrivial L] (φ : K →+* L) {R : ℕ} {z : K} (h : aux_sym_1701 R (φ z)) : aux_sym_1701 R z :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (map_eq_zero φ).1 ((Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).symm.trans k.2.2.2)⟩
theorem aux_lem_32291 {K : Type} [CommRing K] {R : ℕ} {z : K} (b : aux_sym_6058 R) (c : ℕ) (l : c ≤ 16) (h : c * z ^ 4 = 1) : aux_sym_1701 R z := by
  have k : ∀ i, (Polynomial.monomial 4 (c : ℤ) - 1).coeff i = (if 4 = i then (c : ℤ) else 0) - if i = 0 then 1 else 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_monomial, Polynomial.coeff_one]
  have := aux_sym_105 b (k := 20)
  refine ⟨Polynomial.monomial 4 (c : ℤ) - 1, fun e => by simpa [e] using k 0, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i u => by
    rw [k, if_neg (by omega), if_neg (by omega), sub_zero], fun i => ?_, by simp [Polynomial.aeval_monomial, h]⟩
  rw [k, abs_le]
  split_ifs <;> omega
section
variable {α ι : Type} [AuxNs165 ℝ α] {R : ℕ} (b : aux_sym_6058 R)
include b
theorem of_complex_lem_839 {z : ℂ} (h : aux_sym_1701 R z) : auxDef_6426 ℝ (aux_sym_9569^[8] R) z := fun j => by
  have k : ∀ c : ℂ, 16 * c ^ 4 = 1 → aux_sym_1701 (aux_sym_9569^[8] R) (z * c + starRingEnd ℂ (z * c)) := fun c u =>
    have := aux_lem_24486 h (aux_lem_32291 b 16 le_rfl u) (aux_sym_105 b)
    aux_lem_16060 this (aux_sym_2284 _ this) ((aux_sym_105 b).trans (aux_sym_2349 4 R))
  refine aux_sym_7484 ofRealHom ?_
  fin_cases j
  · convert k (1 / 2) (by norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.re = _ by simp; ring)
  · convert k (-I / 2) (by rw [div_pow, neg_pow, I_pow_four]; norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.im = _ by simp; ring)
theorem aux_decl_883 {P : MvPolynomial (AuxNs165.ι ℝ α) ℂ} (h : AuxNs30 R P) : aux_sym_7951 ℝ (aux_sym_9569^[8] R) fun a : α => eval (fun i => (AuxNs165.e (K := ℝ) a i : ℂ)) P := fun j => by
  classical
  refine ⟨∑ m ∈ P.support, monomial m (AuxNs165.e (K := ℝ) (P.coeff m) j), ⟨(totalDegree_finsetSum_le fun m u => (totalDegree_monomial_le _ _).trans
    ((le_totalDegree u).trans h.1)).trans (aux_sym_2349 _ _), fun m => ?_⟩, fun a => ?_⟩
  · simp only [coeff_sum, coeff_monomial, sum_ite_eq']
    split_ifs
    exacts [of_complex_lem_839 b (h.2 m) j, aux_sym_738 ((aux_sym_105 b).trans (aux_sym_2349 _ _))]
  · simp only [ev, map_sum, eval_monomial]
    rw [eval_eq]
    simp only [← ofReal_pow, ← ofReal_prod]
    fin_cases j
    exacts [(re_sum _ _).trans (sum_congr rfl fun _ _ => re_mul_ofReal _ _), (im_sum _ _).trans (sum_congr rfl fun _ _ => im_mul_ofReal _ _)]
variable (n : aux_decl_368 ℝ α ≤ R)
include n
theorem toC {f : α → ℂ} (h : aux_sym_7951 ℝ R f) : ∃ P, AuxNs30 (aux_sym_9569^[12] R) P ∧ ∀ a, f a = eval (fun i => (AuxNs165.e (K := ℝ) a i : ℂ)) P := by
  choose P p e using h
  have k : ∀ j, AuxNs30 R (map ofRealHom (P j)) := fun j => ⟨(Finset.sup_mono (support_map_subset _ _)).trans (p j).1, fun m =>
    (coeff_map ofRealHom _ m).symm ▸ aux_sym_2284 _ ((p j).2 m)⟩
  refine ⟨∑ j : Fin 2, map ofRealHom (P j) * C (I ^ j.1), sum_of_card_lem_2 (R := aux_sym_9569^[8] R) ((aux_sym_105 b (k := 2)).trans (aux_sym_2349 8 R)) fun j _ => aux_lem_8308 n (k j)
    (mvpoly_lem_295 (aux_lem_32291 b 1 (by omega) (by rw [← pow_mul, mul_comm j.1, pow_mul]; simp))) (aux_sym_105 b), fun a => ?_⟩
  have u : ∀ j, eval (fun i => (AuxNs165.e (K := ℝ) a i : ℂ)) (map ofRealHom (P j)) = (AuxNs165.e (K := ℝ) (f a) j : ℂ) := fun j => by
    rw [e, eval_map]; exact (eval₂_comp ofRealHom _ _).symm
  rw [Fin.sum_univ_two, map_add, map_mul, map_mul, u, u, eval_C, eval_C]
  exact (re_add_im (f a)).symm.trans (congrArg₂ _ (mul_one _).symm (congrArg _ (pow_one _).symm))
theorem prod_mem_of_complex_finset_lem_12 {t : Finset ι} {f : ι → α → ℂ} (c : t.card ≤ R) (h : ∀ i ∈ t, aux_sym_7951 ℝ R (f i)) :
    aux_sym_7951 ℝ (aux_sym_9569^[28] R) fun a => ∏ i ∈ t, f i a := by
  choose! P p e using fun i m => toC b n (h i m)
  simpa only [map_prod, ← Function.iterate_add_apply, fun a => prod_congr rfl fun i m => e i m a] using
    aux_decl_883 (b.trans ((aux_sym_2349 12 R).trans (aux_sym_2349 8 _))) (prod_mem_lem_28 (n.trans (aux_sym_2349 12 R)) (c.trans (aux_sym_2349 12 R)) p)
end
class aux_sym_10572 (α : Type) [AuxNs165 ℂ α] [AuxNs165 ℝ α] : Prop where
  a : ∀ j b, ∃ j', ∀ x : α, AuxNs165.e (K := ℝ) (AuxNs165.e (K := ℂ) x j) b = AuxNs165.e (K := ℝ) x j'
  b : ∀ j', ∃ j b, ∀ x : α, AuxNs165.e (K := ℝ) (AuxNs165.e (K := ℂ) x j) b = AuxNs165.e (K := ℝ) x j'
section
variable {α β σ τ : Type} [AuxNs165 ℂ α] [AuxNs165 ℝ α] [u : aux_sym_10572 α] [Fintype σ] [Fintype τ] {R : ℕ}
instance : aux_sym_10572 ℂ := ⟨fun _ b => ⟨b, fun _ => rfl⟩, fun b => ⟨(), b, fun _ => rfl⟩⟩
instance : aux_sym_10572 Unit := ⟨(·.elim), (·.elim)⟩
instance [AuxNs165 ℂ β] [AuxNs165 ℝ β] [v : aux_sym_10572 β] : aux_sym_10572 (α × β) := ⟨Sum.rec (fun j b => (u.a j b).elim fun k e => ⟨.inl k, (e ·.1)⟩) fun j b => (v.a j b).elim fun k e => ⟨.inr k, (e ·.2)⟩,
  Sum.rec (fun k => let ⟨j, b, e⟩ := u.b k; ⟨.inl j, b, (e ·.1)⟩) fun k => let ⟨j, b, e⟩ := v.b k; ⟨.inr j, b, (e ·.2)⟩⟩
instance : aux_sym_10572 (σ → α) := ⟨fun j b => (u.a j.2 b).elim fun k e => ⟨(j.1, k), fun x => e (x j.1)⟩,
  fun k => let ⟨j, b, e⟩ := u.b k.2; ⟨(k.1, j), b, fun x => e (x k.1)⟩⟩
instance : aux_sym_10572 (Matrix σ τ α) := inferInstanceAs (aux_sym_10572 (σ → τ → α))
variable (b : aux_sym_6058 R) (n' : aux_decl_368 ℂ α ≤ R) (n : aux_decl_368 ℝ α ≤ R)
include b n n'
theorem aux_sym_10716 {P : MvPolynomial (AuxNs165.ι ℂ α) ℂ} (h : AuxNs30 R P) : aux_sym_7951 ℝ (aux_sym_9569^[48] R) fun a : α => ev a P := by
  choose Q q e using fun j => toC b n (f := fun a : α => AuxNs165.e (K := ℂ) a j) fun c => (u.a j c).elim fun k e =>
    ⟨X k, aux_sym_10128 (aux_sym_105 b) k, fun a => (e a).trans (eval_X _).symm⟩
  have l := aux_sym_2349 12 R
  exact (congrArg _ (_root_.funext fun a => (congrArg (eval · P) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm)).mpr
    (aux_decl_883 (b.trans (l.trans (aux_sym_2349 28 _))) (of_mvpoly_card_lem_2 (n.trans l) (n'.trans l) ((aux_sym_105 b).trans l) q (aux_sym_2248 h l)))
theorem aux_decl_24 [AuxNs165 ℂ β] [AuxNs165 ℝ β] [v : aux_sym_10572 β] {f : α → β} (h : aux_sym_7951 ℂ R f) : aux_sym_7951 ℝ (aux_sym_9569^[48] R) f := fun k =>
  let ⟨j, c, e⟩ := v.b k; let ⟨_, p, q⟩ := h j
  (aux_sym_10716 b n' n p c).imp fun _ r => ⟨r.1, fun a => ((e _).symm.trans (congrArg (AuxNs165.e (K := ℝ) · c) (q a))).trans (r.2 a)⟩
theorem aux_lem_14182 {S : α → Prop} (h : aux_sym_7604 R S) : aux_sym_6662 (aux_sym_9569^[48] R) S := fun _ a _ a' e => h () a () a' fun P Q p q => by
  have k : ∀ {a a' : α}, Eqv auxDef_4665 (aux_sym_9569^[48] R) () a () a' → ev a P = ev a Q → ev a' P = ev a' Q := fun e r => (AuxNs165.e (K := ℝ)).injective
    (_root_.funext fun c => le_antisymm (rel (T := auxDef_4665) (co (aux_sym_10716 b n' n p) c) (co (aux_sym_10716 b n' n q) c) _ _ _ _ e (congrArg (AuxNs165.e · c) r).le)
      (rel (T := auxDef_4665) (co (aux_sym_10716 b n' n q) c) (co (aux_sym_10716 b n' n p) c) _ _ _ _ e (congrArg (AuxNs165.e · c) r).ge))
  exact ⟨k e, k (aux_lem_7241 e)⟩
end
theorem of_complex_lem_552 {α : Type} [AuxNs165 ℂ α] {R : ℕ} (b : aux_sym_6058 R) (n' : aux_decl_368 ℂ α ≤ R) {S : α → Prop} (h : aux_sym_7604 R S) : aux_sym_5796 (aux_sym_9569^[12] R) fun _ => S := fun O a O' a' e => h () a () a' fun P Q p q => by
  have l := aux_sym_2349 8 R
  have k : AuxNs30 (aux_sym_9569^[4] (aux_sym_9569^[8] R)) (∑ i, cond i P (C ((-1 : ℤ) : ℂ) * Q)) := sum_of_card_lem_2 ((aux_sym_105 b (k := 2)).trans l)
    fun | true, _ => aux_sym_2248 p l | false, _ => aux_lem_8308 n' (mvpoly_lem_295 (aux_lem_17504 (by simpa using aux_sym_105 b (k := 1)) (aux_sym_105 b))) q (aux_sym_105 b)
  have := e _ _ k (mvpoly_lem_295 (aux_sym_738 ((aux_sym_105 b).trans (aux_sym_2349 12 R))))
  simpa [complexDef_579, auxDef_12410, ev, add_neg_eq_zero] using this
theorem aux_sym_7063 : AuxNs3713 := fun σ _ R S b n h => by
  have n' : aux_decl_368 ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  refine ⟨aux_lem_13039 (aux_lem_14182 (b.trans (aux_le_lem_10351 R)) (n'.trans (aux_le_lem_10351 R)) ((Fintype.card_prod σ (Fin 2)).trans_le (aux_sym_351 n (aux_sym_105 b (k := 2))))
    (aux_lem_13039 h (aux_le_lem_10351 R))) (aux_le_lem_5047 (k := 49) b), aux_lem_13039 (of_complex_lem_552 b n' h) (aux_le_lem_5047 b), fun τ f x => h () x () _ fun P Q p q => ?_⟩
  have k : ∀ P, AuxNs30 R P → ev (τ ∘ x) P = τ (ev x P) := fun P p => by
    simp only [ev, eval_eq, map_sum, map_mul, map_prod, map_pow, f _ (p.2 _)]; rfl
  rw [k P p, k Q q]
  exact τ.injective.eq_iff.symm
theorem aux_le_lem_2368 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem aux_lem_30067 (aux_sym_7314 : auxDef_5996) (aux_sym_638 : complexDef_149) : submoduleComplexCardDef := fun σ _ R U b n h => by
  classical
  have n' : aux_decl_368 ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  have aux_sym_7584 : aux_sym_7951 ℂ R (Prod.snd : Unit × (σ → ℂ) → _) := fun j => aux_lem_13574 (K := ℂ) (α := Unit × (σ → ℂ)) (aux_sym_105 b) (Sum.inr j)
  have aux_sym_2072 : ∀ i (c : ℤ), |c| ≤ 1 → aux_sym_7604 (A 1 R) fun p : Unit × (σ → ℂ) => p.2 i = c := fun i c u => aux_lem_13039 (rel (T := auxDef_12410) (co aux_sym_7584 (i, ()))
    (aux_sym_2745 fun _ => aux_lem_17504 (u.trans (by exact_mod_cast aux_sym_105 b (k := 1))) (aux_sym_105 b))) (aux_le_lem_2368 1 R)
  refine le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun _ k => k.1)
  induction hs : (univ.filter (x · ≠ 0)) using Finset.strongInduction generalizing x with | _ s ih
  obtain rfl | z := em (x = 0)
  · exact zero_mem _
  obtain ⟨i, z⟩ := Function.ne_iff.1 z
  obtain ⟨y, ⟨u, v, w⟩, r⟩ := (aux_sym_7314 Unit (σ → ℂ) _ (b.trans (aux_le_lem_2368 1 R)) (Nat.zero_le _) (n'.trans (aux_le_lem_2368 1 R))
    (fun _ p => p.2 ∈ U ∧ p.2 i = (1 : ℤ) ∧ ∀ j, x j = 0 → p.2 j = (0 : ℤ)) (fun _ _ _ _ e k => ⟨aux_lem_13039 (aux_lem_12417
      ((Fintype.card_sum (α := Empty)).trans_le ((zero_add _).trans_le n')) n' (aux_sym_105 b) aux_sym_7584 h) (aux_le_lem_5047 b) _ _ _ _ e k.1,
      aux_sym_2072 i 1 le_rfl _ _ _ _ e k.2.1, fun j o => aux_sym_2072 j 0 zero_le_one _ _ _ _ e (k.2.2 j o)⟩) () () ((x i)⁻¹ • x)
        ⟨U.smul_mem _ m, by simpa using inv_mul_cancel₀ z, fun j o => by simp [o]⟩).1
  have l := (aux_le_lem_2368 1 R).trans (aux_le_lem_2368 2 _)
  rw [← sub_add_cancel x (x i • y)]
  refine add_mem (ih _ (hs ▸ (ssubset_iff_of_subset fun j o => ?_).2 ⟨i, by simpa using z, by simp [show y i = _ from v]⟩) _
    (sub_mem m (U.smul_mem _ u)) rfl) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, fun j => aux_sym_8505
      (aux_sym_638.1 Unit _ _ (b.trans l) (Nat.zero_le _) (n'.trans l) () y (·.elim) r j) (aux_le_lem_2368 1 _)⟩))
  exact mem_filter.2 ⟨mem_univ j, fun k => (mem_filter.1 o).2 (by simp [k, show y j = _ from w j k])⟩

end aux_sym_4729.K.P
