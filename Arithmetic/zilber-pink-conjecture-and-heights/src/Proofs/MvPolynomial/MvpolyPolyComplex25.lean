import Proofs.MvPolynomial.MvpolyPolyIdeal49
import Proofs.General.AuxLeLemmas198
import Proofs.MvPolynomial.MvpolyMatrixFinrank26

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M.AuxNs3119
open MvPolynomial aux_sym_4729.K AuxNs924 aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.aux_sym_3000 aux_sym_4729.AuxNs4961
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
open aux_sym_6671.aux_sym_67.B (eq_of_complex_lem_220 aux_mem_lem_2020)
variable {T T' : aux_sym_6157} {m : T.aux_sym_6412} {m' : T'.aux_sym_6412} {R R' : ℕ} {F : ℕ → ℕ}
theorem aux_lem_27216 {σ τ K : Type} [CommRing K] (e : σ ≃ τ) {P : MvPolynomial σ K} (h : AuxNs30 R P) : AuxNs30 R (rename e P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun μ => by
    obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective e.surjective μ
    rw [coeff_rename_mapDomain _ e.injective]; exact h.2 d⟩
theorem aux_lem_8788 (h : aux_sym_67 m R) (l : R ≤ R') : aux_sym_67 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, P.aux_lem_13039 h.2.2.2.2.2 l⟩
theorem aux_sym_7434 {f} (h : AuxNs367 m R f) (l : R ≤ R') : AuxNs367 m R' f :=
  h.imp fun _ q => ⟨q.1, q.2.1.trans l, fun i => (q.2.2.1 i).imp fun _ => And.imp_left (aux_sym_2248 · l), q.2.2.2⟩
theorem aux_eq_lem_9284 (e : Ext m m') (y i) : aux_sym_6799 m' y i = aux_sym_6799 m (e.x y) (e.κ i) := (congrArg _ (e.aux_sym_5355.1 i)).trans ((e.act y).2.2 _)
theorem aux_lem_21199 (e : Ext m m') (h : aux_sym_7035 m R) : aux_sym_7035 m' R := by
  obtain ⟨⟨h1, h2, h3, h4, h5, aux_sym_10106⟩, h7⟩ := h
  obtain ⟨x, -⟩ := not_forall.1 (mt aux_lem_25856 T'.aux_sym_5277.1)
  obtain ⟨c, k, -⟩ := ((m'.aux_sym_8060 _).1 ⟨x, rfl⟩).1
  obtain ⟨I, n, -⟩ := m'.aux_sym_8220 x
  have j := eq_of_complex_lem_220 (AuxNs64.P.aux_lem_23440 I) (.mk0 2 two_ne_zero) x
  rw [map_mul] at n
  nth_rw 1 [e.aux_sym_5355.2.2.2] at j
  rw [(e.act _).2.2, (e.act x).1, eq_of_complex_lem_220 (AuxNs64.P.aux_lem_23440 _), ← (e.act x).2.2, ← e.aux_sym_5355.2.2.2, mul_left_inj' (right_ne_zero_of_mul n), e.n] at j
  replace j := Nat.pow_right_injective (le_refl 2) (Nat.cast_injective (R := ℂ) ((Nat.cast_pow _ _).trans (j.trans (Nat.cast_pow 2 _).symm)))
  refine ⟨⟨h1, (Fintype.card_congr e.κ).trans_le h2, le_trans (ge_of_eq ((m.aux_sym_9719.2 _ ((e.aux_sym_5355.2.2.1 c).1 k)).symm.trans (Eq.trans
    (Finsupp.sum_mapDomain_index (h := fun _ n => n) (fun _ => rfl) fun _ _ _ => rfl) (m'.aux_sym_9719.2 c k)))) h3, e.n.trans_le h4,
    (Nat.eq_of_mul_eq_mul_right T.n.succ_pos (Nat.succ_injective j)).ge.trans h5, ?_⟩, fun I => ?_⟩
  · rintro _ _ _ b q ⟨y, rfl⟩
    obtain ⟨y', z⟩ := aux_sym_10106 () (aux_sym_6799 m' y ∘ e.κ.symm) () (b ∘ e.κ.symm) (fun P Q p p' => by
      have := q _ _ (aux_lem_27216 (e.κ.symm.prodCongr (.refl _)) p) (aux_lem_27216 (e.κ.symm.prodCongr (.refl _)) p')
      simp only [aux_sym_4729.ev, eval_rename] at this
      exact this)
      ⟨e.x y, _root_.funext fun i => by simp [aux_eq_lem_9284 e]⟩
    exact ⟨e.x.symm y', _root_.funext fun i => by simp [aux_eq_lem_9284 e, z]⟩
  · obtain ⟨P, p, q⟩ := h7 fun b => e.κ (I (b.cast (congrArg (· + 1) e.n.symm)))
    refine ⟨_, aux_lem_27216 e.κ.symm p, ?_⟩
    rw [e.aux_sym_5355.2.2.2, q, comp_aeval_apply, aeval_rename]
    exact congrArg (aeval · P) (_root_.funext fun i => by simp [e.aux_sym_5355.1])
theorem aux_sym_379 {D : AuxStruct54} {o : AuxNs895 T D} {C : D.AuxNs171} {M} (h : Is o 1 C M m) (c : Fintype.card m.κ ≤ R) : C.r M ≤ R ∧ ∃ a ≤ R,
    ∃ f : m.κ → Fin a → Fin (C.r M), ∀ x, ∃ s ≠ 0, ∀ i, aux_sym_6799 m x i = s * ∏ k, C.θ M (o.pr x) (f i k) := by
  obtain ⟨a, e, v, -⟩ := h.aux_sym_7313
  have k : Fintype.card m.κ = C.r M ^ (a + 1) := by simpa using Fintype.card_congr e
  refine ⟨(Nat.le_self_pow a.succ_ne_zero _).trans (k ▸ c), (le_or_gt (C.r M) 1).elim (fun l => ⟨0, R.zero_le, fun _ => Fin.elim0, fun x => ?_⟩)
    fun l => ⟨_, (Nat.lt_pow_self l).le.trans (k ▸ c), e, fun x => (v x).imp fun s q => ?_⟩⟩
  · obtain ⟨j, n⟩ := m.aux_sym_1398 x
    exact ⟨_, n, fun i => by rw [Fintype.card_le_one_iff.1 (k.trans_le (pow_le_one' l _)) i j, Fin.prod_univ_zero, mul_one]; rfl⟩
  · rw [aux_sym_7922.aux_lem_7875] at q
    exact ⟨fun z => let ⟨i, n⟩ := m.aux_sym_1398 x; n (by rw [q, z, zero_mul]), q⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem mem_of_complex_card_lem_2 (B : aux_sym_6058 R) (L : aux_sym_8736 T T') {e : m.κ → ℕ} {Y : Type} {U : Set Y} {r r' a a' : ℕ} {θ : Y → Fin r → ℂ} {θ' : Y → Fin r' → ℂ}
    {f : m.κ → Fin a → Fin r} {f' : m'.κ → Fin a' → Fin r'} {π : T'.X → Y} (p : ∀ x, π x ∈ U) (aux_sym_6786 : ∀ y ∈ U, ∃ x, ∀ u : ℂˣ, π (u • x) = y)
    (v : ∀ x, ∃ s ≠ 0, ∀ i, aux_sym_6799 m (L.l x) i = s * ∏ k, θ (π x) (f i k)) (v' : ∀ x, ∃ s ≠ 0, ∀ i, aux_sym_6799 m' x i = s * ∏ k, θ' (π x) (f' i k))
    (g : aux_sym_7604 R (complexDef_366 U θ' θ)) (l : r ≤ R ∧ r' ≤ R ∧ a ≤ R ∧ a' ≤ R ∧ Fintype.card m.κ ≤ R ∧ Fintype.card m'.κ ≤ R ∧ ∀ i, e i ≤ R) :
    aux_sym_7604 (A 1 R) fun u : Unit × _ => u.2 ∈ AuxNs78 m m' L e := by
  have k : ∀ x t (s : ℂ), s ≠ 0 → ((aux_sym_2167 e (aux_sym_6799 m (L.l x))).eval t = 0 ↔ ∑ i, (∏ k, (s • θ (π x)) (f i k)) * t ^ e i = 0) := fun x t s n => by
    obtain ⟨c, c0, q⟩ := v x
    simp [aux_sym_2167, Polynomial.eval_finset_sum, q, Finset.prod_mul_distrib, mul_assoc, ← Finset.mul_sum, c0, n]
  rw [show (fun u : Unit × _ => u.2 ∈ AuxNs78 m m' L e) = fun u => ∃ p q s, complexDef_366 U θ' θ (p, q) ∧ ¬ s = 0 ∧ (∀ i, u.2 (.inl i) = s * ∏ k, p (f' i k)) ∧
      ∑ i, (∏ k, q (f i k)) * u.2 (.inr ()) ^ e i = 0 from _root_.funext fun u => propext ⟨?_, ?_⟩]
  · generalize complexDef_366 U θ' θ = G at g
    have : aux_sym_2733 (aux_sym_4813 B) r 0 := ⟨l.1⟩
    have : aux_sym_2733 (aux_sym_4813 B) r' 0 := ⟨l.2.1⟩
    have : aux_sym_2733 (aux_sym_4813 B) a 0 := ⟨l.2.2.1⟩
    have : aux_sym_2733 (aux_sym_4813 B) a' 0 := ⟨l.2.2.2.1⟩
    have : aux_sym_2733 (aux_sym_4813 B) (Fintype.card m.κ) 0 := ⟨l.2.2.2.2.1⟩
    have : aux_sym_2733 (aux_sym_4813 B) (Fintype.card m'.κ) 0 := ⟨l.2.2.2.2.2.1⟩
    have : ∀ i, aux_sym_2733 (aux_sym_4813 B) (e i) 0 := fun i => ⟨l.2.2.2.2.2.2 i⟩
    have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 B) g).comp
    exact aux_lem_3209 B
  · rintro ⟨x, q, z⟩
    obtain ⟨s, n, w⟩ := v' x
    exact ⟨_, _, s, ⟨_, p x, 1, 1, one_ne_zero, one_ne_zero, rfl⟩, n, fun i => (congrFun q i).trans (by rw [w, one_smul]), (k x _ 1 one_ne_zero).1 z⟩
  · rintro ⟨_, _, s, ⟨y, b, t', t, n', n, ⟨⟩⟩, s0, q, z⟩
    obtain ⟨x, w⟩ := aux_sym_6786 y b
    obtain ⟨c, c0, w'⟩ := v' x
    refine ⟨Units.mk0 _ (div_ne_zero (mul_ne_zero s0 (pow_ne_zero a' n')) c0) • x, _root_.funext fun i => (q i).trans (Eq.trans ?_ (aux_sym_4673 _ x i).symm),
      (k _ _ t n).2 (by rwa [w])⟩
    rw [show T'.ev x _ = _ from w' i, ← one_smul ℂˣ x, w, ← mul_assoc, Units.val_mk0, div_mul_cancel₀ _ c0]
    simp [Finset.prod_mul_distrib, mul_assoc]
theorem aux_sym_1171 (aux_sym_407 : auxDef_9569) (g : AuxStruct114 F) (aux_sym_9531 : auxDef_4192 F) (aux_sym_6188 : complexDef_352 F) (L : aux_sym_8736 T T') (h : aux_sym_67 m' R) (c : Fintype.card m.κ ≤ R)
    (c' : Fintype.card (m'.κ ⊕ Unit) ≤ R) (d : aux_sym_7604 R fun u : Unit × _ => u.2 ∈ AuxNs78 m m' L fun i => Fintype.equivFin m.κ i) :
    ∃ L' : aux_sym_8736 T T', L'.l = L.l ∧ L'.b ≤ A 2 (A 9 R) ∧ aux_sym_899 m' (F (A 2 (A 1 (A 1 (A 9 R))))) m L' := by
  obtain ⟨ξ, aux_sym_5889⟩ := (aux_sym_9531 T' m' R h).2.1
  have B := aux_sym_7269 (j := 9) h.1
  have aux_sym_3836 := aux_sym_5928 m m' L (Fin.val_injective.comp (Fintype.equivFin m.κ).injective) aux_sym_5889 (fun i => (Fin.is_lt _).le) (aux_sym_151 c) (aux_sym_151 c') (D := A 1 (A 9 R))
    (by rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
        exact (aux_sym_4375.iterate 24 ((Nat.le_mul_self _).trans (aux_le_lem_4 _))).trans (aux_le_lem_5047 B (k := 25)))
    (((aux_sym_407 Unit _ R _ () h.1 (P.aux_sym_105 h.1 (k := 0)) c' d).2 _ (Set.mem_insert _ _)).2 (·.elim)).le
  have wt := fun z (q : auxDef_241 (A 1 (A 9 R)) (aux_sym_6799 m' ξ, z)) => (AuxNs366.aux_lem_6471 (m'.κ → ℂ) ℂ _ (aux_sym_7269 (aux_sym_7269 B)) (aux_sym_151 (aux_sym_151 (aux_sym_151 (by simpa [aux_decl_368, AuxNs165.ι] using h.2.1))))
    (P.aux_sym_105 (aux_sym_7269 (aux_sym_7269 B)) (k := 1)) _ (of_card_lem_52 (aux_sym_7269 B) (aux_sym_151 (aux_sym_151 h.2.1))) () _ _ q).2 (of_complex_lem_784 _).countable
  haveI := (of_complex_lem_784 (R := A 1 (A 9 R)) (aux_sym_6799 m' ξ)).to_subtype
  obtain ⟨N, W, e⟩ := (Set.Finite.of_injOn (f := fun (W : m.κ → T'.R) i => T'.ev ξ (W i))
    (t := {u | ∀ i, u i ∈ {c | auxDef_241 (A 1 (A 9 R)) (aux_sym_6799 m' ξ, c)}}) (s := {W | ∃ s, ∀ i, T'.aux_sym_235 ((A 9 R + 1) * Fintype.card m.κ) (W i) ∧
    T'.ev ξ (W i) = s * aux_sym_6799 m (L.l ξ) i ∧ auxDef_241 (A 1 (A 9 R)) (aux_sym_6799 m' ξ, T'.ev ξ (W i))}) (fun _ ⟨_, q⟩ i => (q i).2.2)
    (fun _ _ _ _ q => _root_.funext fun i => aux_sym_5889 (congrFun q i)) (Set.Finite.pi' fun _ => of_complex_lem_784 _)).fin_embedding
  choose s w using fun a => e.le ⟨a, rfl⟩
  obtain ⟨_, ⟨i, -⟩, _, q⟩ := aux_sym_3836 ξ
  obtain ⟨L', l1, aux_sym_7933, aux_sym_1247, aux_sym_2187⟩ := mk m L aux_sym_5889 (Nat.mul_pos (Nat.succ_pos _) (Fintype.card_pos_iff.2 ⟨i⟩)) W (fun a => ⟨s a, fun i => ⟨(w a i).1, (w a i).2.1⟩⟩)
    fun y => let ⟨_, n, q⟩ := aux_sym_3836 y; let ⟨a, z⟩ := e.ge q; ⟨a, by rwa [z]⟩
  refine ⟨L', l1, aux_sym_7933.trans_le (aux_sym_255 B (ad (j := 0) B le_rfl (P.aux_sym_105 B (k := 1))) (aux_sym_151 (aux_sym_151 c))), aux_sym_1247.trans_le (le_trans ?_ ((aux_sym_9569 (j := 0) (aux_sym_7269 (aux_sym_7269 (aux_sym_7269 B))) (wt _ (q i).2.2).2 (aux_sym_151 (aux_sym_151 (aux_sym_151 (aux_sym_151 (aux_sym_151 c)))))).trans
    ((aux_le_lem_8047 (by omega)).trans (g.le _)))), fun a i => (aux_sym_2187 a i).elim fun b z => z ▸ (aux_sym_6188 T' m' _ (aux_lem_8788 h (aux_sym_151 (aux_sym_151 (aux_sym_151 (aux_sym_151 le_rfl))))) _).1 ξ aux_sym_5889
      (wt _ (w b i).2.2).1⟩
  have := Nat.card_le_card_of_injective (fun a i => (⟨_, (w a i).2.2⟩ : {c | auxDef_241 (A 1 (A 9 R)) (aux_sym_6799 m' ξ, c)}))
    fun a b z => W.injective (_root_.funext fun i => aux_sym_5889 (congrArg Subtype.val (congrFun z i)))
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := m.κ), Nat.card_eq_fintype_card (α := Fin N), Fintype.card_fin] at this
  exact this
theorem aux_lem_20184 (aux_sym_6542 : aux_sym_3000.auxDef_3939) (aux_sym_407 : auxDef_9569) (g : AuxStruct114 F) {S : aux_sym_10109} (nm : AuxNs3439 F S) (aux_sym_9531 : auxDef_4192 F) (aux_sym_6188 : complexDef_352 F) : auxDef_3633 (aux_sym_8270 F) S := by
  rintro D _ M T o m R ⟨I, rfl⟩ D₁ _ M₁ T₁ o₁ m₁ α z ⟨I₁, rfl⟩ s1 s2 aux_sym_4565
  obtain ⟨⟨B, -, ⟨p, t, l⟩, ms, -⟩, B₁, -, ⟨p₁, t₁, l₁⟩, ms₁, -⟩ := And.intro I.sz I₁.sz
  obtain ⟨T', m', e, L, can, pr, aux_sym_5811⟩ := aux_sym_6542 D _ M T o m p t I.is D₁ _ M₁ T₁ o₁ m₁ p₁ t₁ I₁.is α z aux_sym_4565
  have u : ∀ R, R ≤ F R := fun R => (aux_sym_151 le_rfl).trans (g.le R)
  have ms' := aux_lem_21199 e ms₁
  obtain ⟨⟨r1, a, a1, f, v⟩, r2, a', a2, f', v'⟩ := And.intro (aux_sym_379 I.is (ms.1.2.1.trans (u R))) (aux_sym_379 I₁.is (ms₁.1.2.1.trans (u R)))
  obtain ⟨L', l1, aux_sym_7933, aux_sym_1247, aux_sym_2187⟩ := aux_sym_1171 aux_sym_407 g aux_sym_9531 aux_sym_6188 L (aux_lem_8788 ms'.1 (aux_sym_151 (u R))) (aux_sym_151 (ms.1.2.1.trans (u R))) (Fintype.card_sum.trans_le
    (ad (j := 0) (B.1.trans (u R)) (ms'.1.2.1.trans (u R)) (P.aux_sym_105 (B.1.trans (u R)) (k := 1)))) (mem_of_complex_card_lem_2 (B.1.trans (u R)) L (π := fun x => o₁.pr (e.x x))
      (f' := fun i => f' (e.κ i)) (fun _ => aux_mem_lem_2020 _) (fun y k => ⟨e.x.symm (o₁.sec y), fun u => by
        rw [(e.act _).1, e.x.apply_symm_apply]; exact ((o₁.im.2 _ _).2 ⟨u, rfl⟩).symm.trans (o₁.sc y k).1⟩) (fun x => by simpa only [pr] using v (L.l x))
      (fun x => (v' (e.x x)).imp fun _ => And.imp_right fun q i => (aux_eq_lem_9284 e x i).trans (q _)) (nm.aux_sym_8744 _ _ α z _ _ R B₁ B ⟨p₁, t₁, l₁⟩ ⟨p, t, l⟩ s1 s2 ⟨aux_sym_4565.lie, aux_sym_4565.aux_sym_5619, aux_sym_4565.mem⟩)
      ⟨r1, r2, a1, a2, ms.1.2.1.trans (u R), ms'.1.2.1.trans (u R), fun i => (Fin.is_lt _).le.trans (ms.1.2.1.trans (u R))⟩)
  have k : F (A 2 (A 1 (A 1 (A 9 (A 1 (F R)))))) ≤ aux_sym_8270 F R := by
    rw [aux_eq_lem_6854, aux_eq_lem_6854, aux_eq_lem_6854, aux_eq_lem_6854]
    exact (g.mono (aux_sym_4136 g (n := 2) (by omega) _)).trans (Function.monotone_iterate_of_id_le u (show 4 ≤ 99 by omega) R)
  exact ⟨T', m', e, L', can, ms', ⟨aux_sym_1247.trans k, fun a i => aux_sym_7434 (aux_sym_2187 a i) k⟩, aux_sym_7933.trans (by rw [aux_eq_lem_6854, aux_eq_lem_6854]; exact aux_le_lem_6760 g (by omega)), l1 ▸ pr, aux_sym_5811⟩
theorem aux_sym_6455 {S : aux_sym_10109} (h : auxDef_3633 F S) : M.auxDef_3939 F S := fun D M T o m R I D₁ M₁ T₁ o₁ m₁ α z I₁ s1 s2 aux_sym_4565 _ =>
  let ⟨T', m', e, L, a, b, c, _, d⟩ := h D _ M T o m R ⟨I, rfl⟩ D₁ _ M₁ T₁ o₁ m₁ α z ⟨I₁, rfl⟩ s1 s2 aux_sym_4565; ⟨T', m', e, L, a, b, c, d⟩
end aux_sym_4729.M.AuxNs3119
