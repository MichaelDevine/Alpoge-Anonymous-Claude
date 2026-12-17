import Proofs.NumberField.NumberFieldMvpolyPoly139
import Proofs.Norm.NormLe3
import Proofs.MvPolynomial.MvpolySubmoduleComplexLe
import Proofs.Polynomial.PolyIdealRingHom3
import Proofs.Valuation.ValuationDerivationKaehlerEq5

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M.AuxNs2740
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000 Matrix MvPolynomial AuxNs924
attribute [local irreducible] aux_sym_9569
variable {R R' : ℕ} {V V' : ValuationSubring ℂ} {κ ι : Type}
section
variable {α β γ : Type} [AuxNs165 ℂ α] [AuxNs165 ℂ β] [AuxNs165 ℂ γ] {a a' : α}
def aux_sym_6738 (V : ValuationSubring ℂ) (a : α) (V' : ValuationSubring ℂ) (a' : α) : Prop := ∀ i j : Option (AuxNs165.ι ℂ α),
  V.valuation (i.elim 1 (AuxNs165.e a)) ≤ V.valuation (j.elim 1 (AuxNs165.e a)) ↔ V'.valuation (i.elim 1 (AuxNs165.e a')) ≤ V'.valuation (j.elim 1 (AuxNs165.e a'))
def aux_sym_8100 (χ : Finset (κ →₀ ℕ)) (V : ValuationSubring ℂ) (w : κ → ℂ) : Prop := (∀ i, V.valuation (w i) ≤ V.valuation 1) ∧
  ∃ c ∈ χ, ∀ i ∈ c.support, V.valuation 1 ≤ V.valuation (w i)
theorem aux_sym_6738.aux_decl_444 (h : aux_sym_6738 V a V' a') (χ : Finset (κ →₀ ℕ)) (k : κ → AuxNs165.ι ℂ α) : aux_sym_8100 χ V (AuxNs165.e a ∘ k) ↔ aux_sym_8100 χ V' (AuxNs165.e a' ∘ k) :=
  (forall_congr' fun i => h (some (k i)) none).and (exists_congr fun _ => and_congr_right' (forall₂_congr fun i _ => h none (some (k i))))
theorem aux_sym_79 (b : aux_sym_6058 R) (c : aux_decl_368 ℂ α ≤ R) {G : α → Prop} (g : aux_sym_7604 R G) {Φ : ValuationSubring ℂ → α → Prop}
    (φ : ∀ V a V' a', aux_sym_6738 V a V' a' → Φ V a → Φ V' a') (h : aux_sym_3372 fun _ V => ∀ a, G a → Φ V a) : Ab (A 2 R) fun _ V => ∀ a, G a → Φ V a := by
  have l := aux_le_lem_2368 1 R
  have b' : 65536 ≤ R := b
  refine K.AuxNs366.aux_decl_395 _ (fun V _ => ∀ a, G a → Φ V a) (b'.trans (aux_le_lem_2368 2 R)) (fun w _ w' _ e s a' u => ?_) fun n => ?_
  · obtain ⟨a, e⟩ := K.AuxNs366.aux_lem_23891 Unit α (A 1 R) (b'.trans l) (Nat.zero_le _) (c.trans l) w' () w () (fun P Q p q => (e P Q p q).symm) a'
    replace e : Eqv complexDef_579 (A 1 R) w' a' w a := aux_lem_27983 (a := ((), a')) (a' := ((), a)) e
    have k : ∀ i : Option (AuxNs165.ι ℂ α), AuxNs30 (A 1 R) (i.elim (C ((1 : ℤ) : ℂ)) X : MvPolynomial _ ℂ) ∧
        ∀ a : α, aux_sym_4729.ev a (i.elim (C ((1 : ℤ) : ℂ)) X) = i.elim 1 (AuxNs165.e a) := by
      rintro (_ | i)
      exacts [⟨mvpoly_lem_295 (aux_lem_17504 (abs_le.2 ⟨by omega, by omega⟩) (by omega)), fun _ => by simp [aux_sym_4729.ev]⟩, ⟨aux_sym_10128 (by omega) i, fun _ => eval_X _⟩]
    refine φ _ a _ a' (fun i j => ?_) (s a (g () a' () a (fun P Q p q => ?_) u))
    · rw [← (k i).2, ← (k i).2, ← (k j).2, ← (k j).2]; exact (e _ _ (k i).1 (k j).1).symm
    · simpa [complexDef_579, auxDef_12410, aux_sym_4729.ev, sub_eq_zero] using e _ _ (aux_sym_2248 (aux_sym_4970.aux_lem_26662 p q (by omega)) (aux_le_lem_5047 b)) (mvpoly_lem_295 (aux_sym_738 (by omega)))
  obtain ⟨N, o, h⟩ := h
  obtain ⟨p, u, v⟩ := Nat.exists_infinite_primes (n + N + 1)
  have := (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 v.ne_zero)).2 (Nat.prime_iff_prime_int.1 v)
  obtain ⟨W, w⟩ := AuxNs462.T.aux_sym_195 (Int.castRingHom ℂ).injective_int (.span {(p : ℤ)})
  replace w : W.valuation p < 1 := by simpa using (w p).2.2 (Ideal.mem_span_singleton_self _)
  exact ⟨p, v, by omega, W, w, h p v (Nat.not_dvd_of_pos_of_lt o (by omega)) W w⟩
theorem complex_lem_202 {b : β} (h : aux_sym_9152 ℂ R a b) (l : R ≤ R') : aux_sym_9152 ℂ R' a b := fun j => (h j).imp fun _ h => ⟨aux_sym_2248 h.1 l, h.2⟩
theorem complex_lem_96 {b : β} {c : γ} (h : aux_sym_9152 ℂ R b c) : aux_sym_9152 ℂ R (a, b) c := fun j => by
  obtain ⟨P, p, q, t, u⟩ := h j
  have e : ∀ t : ℂ, aux_sym_4729.ev ((a, b), t) (rename (Sum.map .inr id) P) = aux_sym_4729.ev (b, t) P := fun t =>
    (eval_rename _ _ P).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  exact ⟨_, of_mvpoly_lem_49 (Sum.inr_injective.sumMap Function.injective_id) p, (e _).trans q, t, (e t).trans_ne u⟩
theorem aux_sym_4790 [Fintype κ] : aux_decl_368 ℂ (κ → ℂ) = Fintype.card κ := (Fintype.card_prod κ Unit).trans (by simp)
theorem aux_sym_8313 [Fintype κ] [Fintype ι] (p : Fintype.card κ ≤ R) (q : Fintype.card ι ≤ R) : aux_decl_368 ℂ ((κ → ℂ) × (ι → ℂ)) ≤ A 1 R :=
  (Fintype.card_sum.trans_le (add_le_add (aux_sym_4790.trans_le p) (aux_sym_4790.trans_le q))).trans
    (le_trans (by omega) ((aux_sym_4970.aux_decl_362 le_rfl).trans (ack_le_ack (by omega) (le_refl R))))
end
theorem aux_lem_18205 {P} (h : Ab R P) (l : R ≤ R') : Ab R' P := fun p a b => h p a (l.trans_lt b)
variable {T T₁ : aux_sym_6157} {m m' : T.aux_sym_6412} {f : T.R} {x : T.X}
theorem aux_lem_8788 (h : aux_sym_67 m R) (l : R ≤ R') : aux_sym_67 m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, fun _ _ _ _ e => h.2.2.2.2.2 _ _ _ _ (aux_sym_4970.aux_lem_18997 e l)⟩
theorem aux_sym_7434 (h : AuxNs367 m R f) (l : R ≤ R') : AuxNs367 m R' f :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).imp fun _ k => ⟨aux_sym_2248 k.1 l, k.2⟩, h.2.2.2⟩
theorem aux_iff_lem_218 : m.aux_sym_3628 V x ↔ aux_sym_8100 m.χ V (aux_sym_6799 m x) := by
  simp only [aux_sym_8100, map_one, aux_sym_6412.aux_sym_3628, ← V.valuation_le_one_iff]
  refine and_congr_right fun h => exists_congr fun c => and_congr_right' ?_
  simp only [aux_sym_6412.aux_sym_176, Finsupp.prod, map_prod, map_pow]
  exact (Finset.prod_eq_one_iff_of_le_one' fun i _ => pow_le_one₀ zero_le' (h i)).trans (forall₂_congr fun i a =>
    (pow_eq_one_iff_of_nonneg zero_le' (Finsupp.mem_support_iff.1 a)).trans (h i).ge_iff_eq.symm)
theorem mem_of_alg_hom_lem_49 {m₁ : T₁.aux_sym_6412} (φ : T.R →ₐ[aux_sym_4014] T₁.R) (a : ∀ i, φ (m.z i) ∈ m₁.B V ⊥) (h : f ∈ m.B V ⊥) : φ f ∈ m₁.B V ⊥ :=
  have k : ∀ f ∈ m.A V ⊤, φ f ∈ m₁.B V ⊥ := m.aux_sym_4136 (S := (m₁.B V ⊥).comap (φ : T.R →+* T₁.R))
    (fun c h => show φ _ ∈ m₁.B V ⊥ from φ.commutes c ▸ m₁.aux_le_lem_1756 bot_le (m₁.aux_sym_3826 h)) a
  m₁.aux_sym_7997.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, isIntegral_trans (A := integralClosure (m₁.A V ⊤) T₁.R) _
    ((m.aux_sym_7997.1 h).2.map_of_comp_eq (((φ : T.R →+* T₁.R).comp (m.A V ⊤).subtype).codRestrict _ fun b => (m₁.aux_sym_7997.1 (k _ b.2)).2)
      (φ : T.R →+* T₁.R) rfl)⟩
theorem aux_sym_74 (g : T.G) (f : T.R) : T.ρ g (T.ρ g⁻¹ f) = f := by rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
theorem aux_sym_1812 (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [← T.aux_sym_2867 g, aux_sym_74]
theorem aux_sym_347 (m : T.aux_sym_6412) (f : T.R) (x : T.X) : {b | ∃ y, aux_sym_6799 m y = aux_sym_6799 m x ∧ T.ev y f = b}.Finite := by
  obtain ⟨P, a, b, c⟩ := m.aux_decl_124 f
  refine (Polynomial.finite_setOf_isRoot (a.map (T.ev x : T.R →+* ℂ)).ne_zero).subset ?_
  rintro _ ⟨y, e, rfl⟩
  rw [show P.map (T.ev x : T.R →+* ℂ) = P.map (T.ev y : T.R →+* ℂ) from Polynomial.ext fun n => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact Algebra.adjoin_le (S := AlgHom.equalizer (T.ev x) (T.ev y)) (by rintro _ ⟨i, rfl⟩; exact (congrFun e i).symm) ((m.full _).1 (c n).1)]
  exact Polynomial.IsRoot.map b
variable {F : ℕ → ℕ} (g : AuxStruct114 F)
include g
theorem aux_sym_624 (j : ℕ) (x : ℕ) (h : j ≤ 9 := by omega) : A j x ≤ F x := (aux_lem_29977 h x).trans (g.le x)
theorem aux_decl_371 (j : ℕ) (h : j ≤ 99 := by omega) : F^[j] R ≤ aux_sym_8270 F R := Function.monotone_iterate_of_id_le (aux_sym_624 g 0) h R
theorem aux_sym_8744 (aux_sym_4045 : auxDef_6583 F) (h : aux_sym_67 m R) [Fintype ι] (u : ι → T.R) (c : Fintype.card ι ≤ R) (s : ∀ i, AuxNs367 m R (u i))
    (Φ : ValuationSubring ℂ → (m.κ → ℂ) × (ι → ℂ) → Prop) (φ : ∀ V a V' a', aux_sym_6738 V a V' a' → Φ V a → Φ V' a')
    (a : aux_sym_3372 fun _ V => ∀ x, Φ V (aux_sym_6799 m x, fun i => T.ev x (u i))) : Ab (F (F R)) fun _ V => ∀ x, Φ V (aux_sym_6799 m x, fun i => T.ev x (u i)) :=
  fun p b d V e x => aux_lem_18205 (aux_sym_79 (le_trans h.1 (aux_sym_624 g 0 R)) ((aux_sym_8313 h.2.1 c).trans (aux_sym_624 g 1 R)) (aux_sym_4045 T m R h ι u c s) φ
    (AuxNs2729.aux_lem_2477 a fun _ _ k => Set.forall_mem_range.2 k)) (aux_sym_624 g 2 _) p b d V e _ ⟨x, rfl⟩
theorem aux_sym_4440 (aux_sym_4045 : auxDef_6583 F) : auxDef_9806 (aux_sym_8270 F) := fun T m R h ι _ f u c a b P e o => by
  subst e
  exact aux_lem_18205 (aux_sym_8744 g aux_sym_4045 (aux_lem_8788 h (aux_sym_624 g 0 R)) (fun o : Option ι => o.elim f u) (Fintype.card_option.trans_le
    ((c.trans_lt (lt_ack_right 6 R)).trans_le (aux_sym_624 g 1 R))) (by rintro (_ | i); exacts [aux_sym_7434 a (aux_sym_624 g 0 R), aux_sym_7434 (b i) (aux_sym_624 g 0 R)])
    (fun V w => ∃ i, V.valuation (w.2 none) ≤ V.valuation (w.2 (some i)))
    (fun _ _ _ _ k => .imp fun i => (k (some (.inr (none, ()))) (some (.inr (some i, ())))).1) o) (aux_decl_371 g 3)
theorem aux_sym_9828 (aux_sym_4919 : aux_sym_6671.aux_sym_3000.auxDef_11408) (en : complexDef_352 F) (aux_sym_4045 : auxDef_6583 F) : M.auxDef_11408 (aux_sym_8270 F) := fun T₁ m₁ R h T m L h' l p a b V c => by
  have e : ∀ V y j, (∃ t : ℂˣ, t.1 = L.s j y ∧ m.aux_sym_3628 V (t • L.l y)) ↔ aux_sym_8100 m.χ V fun i => T₁.ev y (L.lam j (m.z i)) := fun V y j => by
    refine ⟨fun ⟨t, u, v⟩ => by simp only [AuxNs2729.aux_eq_lem_8344 L u]; exact aux_iff_lem_218.1 v, fun v => ?_⟩
    obtain ⟨c, u, w⟩ := v.2
    obtain ⟨i, k⟩ := Finsupp.support_nonempty_iff.2 fun o : c = 0 => m.aux_sym_9719.1.ne' ((m.aux_sym_9719.2 c u).symm.trans (by rw [o, map_zero]))
    have n : L.s j y ≠ 0 := fun o => by simpa [(L.ev.2 j 1 _ (m.aux_sym_7014 i)).2 y, o] using w i k
    simp only [AuxNs2729.aux_eq_lem_8344 L (t := .mk0 _ n) rfl] at v
    exact ⟨.mk0 _ n, rfl, aux_iff_lem_218.2 v⟩
  refine ⟨fun j f => mem_of_alg_hom_lem_49 _ fun i => aux_lem_18205 ((en T₁ m₁ R h _).2 (l.2 j i)).2.1 (aux_decl_371 g 0) p a b V c, fun y k => ?_⟩
  exact (aux_lem_18205 (aux_sym_8744 g aux_sym_4045 (aux_lem_8788 h (aux_sym_624 g 0 R)) (fun i : Fin L.N × m.κ => L.lam i.1 (m.z i.2)) ((Fintype.card_prod _ _).trans_le
    ((aux_sym_4970.aux_sym_611 ((Fintype.card_fin _).trans_le l.1) h'.2.1).trans ((aux_le_lem_5047 (k := 1) h.1).trans (aux_sym_624 g 1 R))))
    (fun i => aux_sym_7434 (l.2 i.1 i.2) (aux_sym_624 g 0 R)) (fun V w => aux_sym_8100 m₁.χ V w.1 → ∃ j, aux_sym_8100 m.χ V fun i => w.2 (j, i))
    (fun _ _ _ _ k u v => (u ((k.aux_decl_444 _ fun i => .inl (i, ())).2 v)).imp fun j => (k.aux_decl_444 _ fun i => .inr ((j, i), ())).1)
    (AuxNs2729.aux_lem_2477 (aux_sym_4919 T T₁ m m₁ L).1 fun _ V k y u => (k.2 y (aux_iff_lem_218.2 u)).imp fun j => (e V y j).1)) (aux_decl_371 g 3) p a b V c y
      (aux_iff_lem_218.1 k)).imp fun j => (e V y j).2
end aux_sym_4729.M.AuxNs2740
