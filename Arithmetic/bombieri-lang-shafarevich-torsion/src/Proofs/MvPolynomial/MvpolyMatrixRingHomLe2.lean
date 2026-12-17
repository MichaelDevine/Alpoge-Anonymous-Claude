import Proofs.MvPolynomial.MvpolyPolyMatrixLe3
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix24
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly11

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.T
open aux_sym_10004.K
open AuxNs (aux_sym_7787 AuxNs781)
open MvPolynomial hiding funext
open Matrix hiding map
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 auxDef_4243 auxDef_6681)
variable {K L : Type} [Field K] [Field L] {N e M : ℕ} {H : ℝ}

theorem aux_sym_7570.aux_decl_179 {v : AbsoluteValue L ℝ} {w : ℝ} (h : aux_sym_7570 v w) (x y : auxDef_270 L 1) :
    v (aux_decl_179 x y) ≤ w * ((⨆ s, v (x s)) * ⨆ s, v (y s)) := by
  have a : ∀ i j, v (x i * y j) ≤ (⨆ s, v (x s)) * ⨆ s, v (y s) := fun i j => (map_mul v _ _).trans_le (mul_le_mul
    (Finite.le_ciSup (fun s => v (x s)) i) (Finite.le_ciSup (fun s => v (y s)) j) (v.nonneg _)
    (Real.iSup_nonneg fun _ => v.nonneg _))
  rw [aux_sym_10004.T.aux_decl_179, sub_eq_add_neg]
  exact h.add (a 0 1) ((v.map_neg _).trans_le (a 1 0))
theorem prod_le_lem_32 (y : Fin M × Fin 4 → auxDef_270 aux_sym_7787 1) (aux_sym_3129 : ∀ p, y p ≠ 0) (h : ∀ p, aux_decl_70 (y p) ≤ H) :
    aux_decl_70 ![∏ j, aux_decl_179 (y (j, 0)) (y (j, 2)) * aux_decl_179 (y (j, 1)) (y (j, 3)),
      ∏ j, aux_decl_179 (y (j, 0)) (y (j, 3)) * aux_decl_179 (y (j, 1)) (y (j, 2))] ≤ M * (2 + 4 * H) := by
  obtain ⟨L, _, _, j, x, -, e, -⟩ := aux_sym_10004.X.number_field_ring_hom_eq_lem_3 (Function.uncurry y) (Function.uncurry y)
  obtain ⟨x, rfl⟩ : ∃ x : Fin M × Fin 4 → auxDef_270 L 1, y = fun p => j ∘ x p :=
    ⟨fun p i => x (p, i), funext fun p => funext fun i => congrFun e (p, i)⟩
  have a := aux_decl_295 ![∏ l, aux_decl_179 (x (l, 0)) (x (l, 2)) * aux_decl_179 (x (l, 1)) (x (l, 3)),
      ∏ l, aux_decl_179 (x (l, 0)) (x (l, 3)) * aux_decl_179 (x (l, 1)) (x (l, 2))] x
    (fun p z => aux_sym_3129 p (funext fun i => (congrArg j (congrFun z i)).trans (map_zero j))) (fun _ => 1) (2 * M) fun v w a => by
      have b : w ^ (2 * M) * ∏ p, (⨆ s, v (x p s)) ^ 1 = ∏ l : Fin M, w ^ 2 * ∏ k, ⨆ s, v (x (l, k) s) := by
        simp only [pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.prod_prod_type, pow_mul]
      rw [b]
      have k : ∀ a1 a2 a3 aux_sym_6438 : Fin 4, (∀ u : Fin 4 → ℝ, ∏ k, u k = u a1 * u a2 * (u a3 * u aux_sym_6438)) →
          v (∏ l, aux_decl_179 (x (l, a1)) (x (l, a2)) * aux_decl_179 (x (l, a3)) (x (l, aux_sym_6438))) ≤
            ∏ l : Fin M, w ^ 2 * ∏ k, ⨆ s, v (x (l, k) s) := fun _ _ _ _ e => by
        rw [map_prod]
        refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun l _ => ?_
        rw [map_mul, e]
        exact (mul_le_mul (a.aux_decl_179 _ _) (a.aux_decl_179 _ _) (v.nonneg _) ((v.nonneg _).trans (a.aux_decl_179 _ _))).trans_eq (by ring)
      exact Fin.forall_fin_two.2 ⟨k 0 2 1 3 fun u => by rw [Fin.prod_univ_four]; ring,
        k 0 3 1 2 fun u => by rw [Fin.prod_univ_four]; ring⟩
  refine le_trans (le_of_eq (congrArg aux_decl_70 (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))) (((aux_sym_10004.X.finrank_eq_of_number_field_ring_hom_lem_3 j _).trans_le a).trans
    ((add_le_add_right (Finset.sum_le_card_nsmul _ _ H fun p _ => ?_) _).trans_eq ?_))
  · simp [aux_decl_179]
  · simp [aux_decl_179]
  · rw [Nat.cast_one, one_mul]
    exact (aux_sym_10004.X.finrank_eq_of_number_field_ring_hom_lem_3 j _).symm.trans_le (h p)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
theorem eval_le_lem_8 {A B : AuxNs223 aux_sym_7787 1} (a : A.IsHomogeneous M) (b : B.IsHomogeneous M)
    (h : ∀ r, eval r A * eval r B = 0 → aux_decl_70 r ≤ H) {t t' : auxDef_270 aux_sym_7787 1} (t0 : t ≠ 0) (t1 : t' ≠ 0) (ht : aux_decl_70 t ≤ H)
    (ht' : aux_decl_70 t' ≤ H) : aux_decl_70 ![1, eval t A * eval t' B / (eval t B * eval t' A)] ≤ M * (2 + 4 * H) := by
  have H0 := (aux_sym_10004.X.aux_sym_7400 t).trans ht
  obtain z | z := eq_or_ne (eval t B * eval t' A) 0
  · rw [z, div_zero, show ![(1 : aux_sym_7787), 0] = algebraMap ℚ aux_sym_7787 ∘ ![1, 0] from
      funext (Fin.forall_fin_two.2 ⟨(map_one _).symm, (map_zero _).symm⟩), aux_sym_10004.X.finrank_eq_of_number_field_ring_hom_lem_3]
    refine (aux_le_lem_9645 (x := (0 : Unit → ℚ) ^ 0) (Fin.forall_fin_two.2 ⟨.inr ⟨(), .inl (pow_zero _).symm⟩, .inl rfl⟩)).trans ?_
    rw [aux_lem_26450, Nat.cast_zero, zero_mul]
    positivity
  have s : ∀ {G : AuxNs223 aux_sym_7787 1} {u}, G.IsHomogeneous M → eval u G ≠ 0 → ∃ (c : aux_sym_7787) (r : Fin M → auxDef_270 aux_sym_7787 1), c ≠ 0 ∧
      (∀ j, r j ≠ 0 ∧ eval (r j) G = 0) ∧ ∀ t, eval t G = c * ∏ j, aux_decl_179 t (r j) := fun {G u} g n => by
    obtain ⟨c, α, β, e⟩ := split g
    replace e : ∀ t, eval t G = c * ∏ j, aux_decl_179 t ![-β j, α j] := fun t =>
      (e t).trans (congrArg _ (Finset.prod_congr rfl fun j _ => by simp [aux_decl_179, mul_comm]))
    exact ⟨c, _, fun w => n (by rw [e, w, zero_mul]), fun j => ⟨fun w => n (by
      rw [e, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [w]; simp [aux_decl_179]), mul_zero]), by
      rw [e, Finset.prod_eq_zero (Finset.mem_univ j) (sub_eq_zero.2 (mul_comm _ _)), mul_zero]⟩, e⟩
  obtain ⟨c, r, c0, aux_sym_6612, e⟩ := s a (right_ne_zero_of_mul z)
  obtain ⟨c', r', c1, r1, e'⟩ := s b (left_ne_zero_of_mul z)
  refine le_of_eq_of_le ?_ (prod_le_lem_32 (fun p => ![t, t', r' p.1, r p.1] p.2) (fun ⟨j, k⟩ => ?_) fun ⟨j, k⟩ => ?_)
  · rw [← aux_sym_10004.X.aux_eq_lem_5910 _ z, ← aux_sym_10004.X.aux_eq_lem_5910 ![∏ _, _, _] (mul_ne_zero c0 c1)]
    refine congrArg aux_decl_70 (funext (Fin.forall_fin_two.2 ⟨(mul_one _).trans ?_, (mul_div_cancel₀ _ z).trans ?_⟩))
    · change _ = c * c' * ∏ j, aux_decl_179 t (r' j) * aux_decl_179 t' (r j)
      rw [e, e', Finset.prod_mul_distrib]; ring
    · change _ = c * c' * ∏ j, aux_decl_179 t (r j) * aux_decl_179 t' (r' j)
      rw [e, e', Finset.prod_mul_distrib]; ring
  · fin_cases k
    exacts [t0, t1, (r1 j).1, (aux_sym_6612 j).1]
  · fin_cases k
    exacts [ht, ht', h _ (mul_eq_zero_of_right _ (r1 j).2), h _ (mul_eq_zero_of_left (aux_sym_6612 j).2 _)]

theorem eq_of_ring_hom_lem_292 (F : aux_sym_328 K N e) (s : K →+* L) (l : ℕ) : ∀ i, map s ((F.aux_decl_214 l).F i) = ((F.map s).aux_decl_214 l).F i := by
  induction l with
  | zero => exact fun i => (map_pow _ _ _).trans (congrArg (· ^ 1) (map_X _ _))
  | succ l ih => exact fun i => (map_bind₁ _ _ _).trans (congrArg (bind₁ · _) (funext ih))
theorem aux_sym_6944 (F : aux_sym_328 K N e) (h : 2 ≤ e) : AuxNs6173.aux_sym_328 e F.F := ⟨h, F.hom, fun _ a => by_contra fun n => F.aux_ne_zero_lem_1096 n (funext a)⟩
theorem prime_lem_31 [Infinite K] (g : GL (Fin (N + 1)) K) {q : AuxNs223 K N} (h : Prime q) : Prime (bind₁ (aux_sym_328.aux_sym_378 g).F q) :=
  have a : ∀ u v : GL (Fin (N + 1)) K, u.1 * v.1 = 1 → (bind₁ (aux_sym_328.aux_sym_378 v).F).comp (bind₁ (aux_sym_328.aux_sym_378 u).F) = AlgHom.id K _ :=
    fun u v w => AlgHom.ext fun A => MvPolynomial.funext fun y => by
      rw [AlgHom.comp_apply, aux_sym_328.eval_eq_lem_50, aux_sym_328.eval_eq_lem_50, aux_sym_328.aux_eq_lem_12787, aux_sym_328.aux_eq_lem_12787, mulVec_mulVec, w, one_mulVec]; rfl
  (MulEquiv.prime_iff (AlgEquiv.ofAlgHom _ _ (a _ _ g.inv_mul) (a _ _ g.mul_inv))).2 h
def AuxNs200 (k₀ : Subfield L) (g : GL (Fin 3) L) (p : auxDef_270 L 2 → Prop) : Prop :=
  ∃ G : AuxNs223 k₀ 2, AuxNs781 G ∧ ∀ y, eval (g.1 *ᵥ y) (map k₀.subtype G) = 0 ↔ p y
variable {k₀ : Subfield L} {g : GL (Fin 3) L}
theorem aux_lem_22790 : AuxNs200 k₀ g fun _ => False :=
  ⟨1, (AuxNs781.mvpoly_eq_lem_164 (isHomogeneous_one _ _) one_ne_zero).1, fun _ => by simp⟩
theorem AuxNs200.aux_lem_284 {p q : auxDef_270 L 2 → Prop} : AuxNs200 k₀ g p → AuxNs200 k₀ g q → AuxNs200 k₀ g fun y => p y ∨ q y := fun ⟨G, a, b⟩ ⟨G', c, d⟩ =>
  ⟨G * G', a.mul c, fun y => by rw [map_mul, map_mul, mul_eq_zero, b, d]⟩
theorem aeval_eq_zero_of_prime_lem (den : auxDef_4243) (aux_sym_5201 : auxDef_6681) [IsAlgClosed K] [IsAlgClosed L] [CharZero L] [Algebra K L] (c : AuxNs2883 k₀)
    (f : AuxNs.aux_sym_328 K 2) (d2 : 2 ≤ f.d)
    (h : ∀ (y : auxDef_270 L 2) a b, b < a → f.aux_sym_387^[a] y = f.aux_sym_387^[b] y → ∀ i j, (g.1 *ᵥ y) i / (g.1 *ᵥ y) j ∈ k₀)
    (A : AuxNs223 K 2) (aux_sym_2105 : A ≠ 0) (hA : ∀ E, Prime E → E ∣ A → ∃ q m, AuxNs3998.AuxStruct325 f q ∧ E ∣ (f.pow m).pull q) :
    ∃ p, AuxNs200 k₀ g p ∧ (∀ y, p y → p (f.aux_sym_387 y)) ∧ ∀ y, aeval y A = 0 → p y := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : aux_sym_328 L 2 f.d, Φ.aux_sym_47 = f.aux_sym_387 := ⟨aux_sym_328.map ⟨f.F, f.hom, fun y a => by_contra fun n =>
    f.aux_ne_zero_lem_715 n (funext a)⟩ (algebraMap K L), funext fun y => funext fun i => eval_map _ _ _⟩
  have h' : ∀ (y : auxDef_270 L 2) a b, b < a → Φ.aux_sym_47^[a] y = Φ.aux_sym_47^[b] y →
      ∃ (u : L) (x : auxDef_270 k₀ 2), u ≠ 0 ∧ g.1 *ᵥ y = u • k₀.subtype ∘ x := fun y a b w w' => by
    obtain z | z := eq_or_ne (g.1 *ᵥ y) 0
    · exact ⟨1, 0, one_ne_zero, z.trans (one_smul _ _).symm⟩
    obtain ⟨j, z⟩ := Function.ne_iff.1 z
    exact ⟨_, fun i => ⟨_, h y a b w (hΦ ▸ w') i j⟩, z, funext fun i => (mul_div_cancel₀ _ z).symm⟩
  obtain ⟨F, t, t0, hF⟩ := (Φ.conj g g).aux_sym_188 k₀.subtype (aux_iff_lem_112.2 fun G m u _ w => by_contra fun n => by
    obtain ⟨y, a, b, aux_sym_1303, e, z⟩ := den L _ _ _ (aux_sym_6944 Φ d2) _ ((aux_sym_328.aux_sym_378 g).aux_ne_zero_lem_431 one_pos
      ((map_ne_zero_iff _ (map_injective k₀.subtype k₀.subtype.injective)).2 n))
    obtain ⟨r, x, aux_sym_6612, hx⟩ := h' y a b aux_sym_1303 e
    obtain ⟨r', x', -, hx'⟩ := h' (Φ.aux_sym_47 y) a b aux_sym_1303 (by
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      exact congrArg _ e)
    rw [← aux_sym_328.aux_eq_lem_13278 Φ g g, hx, aux_sym_328.aux_eq_lem_12521] at hx'
    exact z (by rw [aux_sym_328.eval_eq_lem_50, aux_sym_328.aux_eq_lem_12787, hx, eval_lem (u.map _), eval_eq_of_mvpoly_lem_5, w x ⟨_, x',
      ((eq_inv_smul_iff₀ (pow_ne_zero _ aux_sym_6612)).2 hx').trans (smul_smul _ _ _)⟩, map_zero, mul_zero])) fun _ a => a
  replace hF : ∀ y, (F.map k₀.subtype).aux_sym_47 (g.1 *ᵥ y) = t • g.1 *ᵥ f.aux_sym_387 y := fun y => funext fun i => by
    rw [← hΦ, ← aux_sym_328.aux_eq_lem_13278 Φ g g]
    exact (congrArg _ (hF i)).trans ((map_mul _ _ _).trans (congrArg (· * _) (eval_C _)))
  have pre : ∀ p, AuxNs200 k₀ g p → ∀ n, AuxNs200 k₀ g fun y => ∃ i < n, p (f.aux_sym_387^[i] y) := fun p a n => by
    induction n with
    | zero => simpa using aux_lem_22790
    | succ n ih =>
      obtain ⟨G, b, b'⟩ := ih
      simp only [Nat.exists_lt_succ_left]
      refine a.aux_lem_284 ⟨bind₁ F.F G, (AuxNs781.mvpoly_eq_lem_164 (b.2.aeval _ F.hom) (F.aux_ne_zero_lem_431 f.d_pos b.1)).1, fun y => ?_⟩
      refine Iff.trans ?_ (b' (f.aux_sym_387 y))
      rw [show map k₀.subtype (bind₁ F.F G) = bind₁ (F.map k₀.subtype).F (map k₀.subtype G) from map_bind₁ _ _ _,
        aux_sym_328.eval_eq_lem_50, hF, eval_lem (b.2.map _), mul_eq_zero, or_iff_right (pow_ne_zero _ t0)]
  have it : ∀ l, ∃ u : L, ∀ y, (F.map k₀.subtype).aux_sym_47^[l] (g.1 *ᵥ y) = u • g.1 *ᵥ f.aux_sym_387^[l] y := fun l => by
    induction l with
    | zero => exact ⟨1, fun y => (one_smul _ _).symm⟩
    | succ l ih => exact ih.elim fun u e => ⟨_, fun y => by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, aux_sym_328.aux_eq_lem_12521, hF, smul_smul]⟩
  have ev : ∀ y (q : AuxNs223 K 2), eval (g.1 *ᵥ y) (bind₁ (aux_sym_328.aux_sym_378 g⁻¹).F (map (algebraMap K L) q)) = aeval y q := fun y q => by
    rw [aux_sym_328.eval_eq_lem_50, aux_sym_328.aux_eq_lem_12787, mulVec_mulVec, g.inv_mul, one_mulVec, eval_map, aeval_def]
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (aux_sym_2105 rfl).elim
  | h₂ A u => exact ⟨_, aux_lem_22790, fun _ => id, fun y => (u.map _).ne_zero⟩
  | h₃ A E a pE ih =>
    obtain ⟨p, p1, p2, aux_sym_838⟩ := ih a fun E' b b' => hA E' b (b'.mul_left _)
    obtain ⟨q, m, ⟨aux_sym_1323, aux_sym_1492, l, aux_sym_7933, s, aux_sym_4257⟩, s', aux_sym_9620⟩ := hA E pE (dvd_mul_right _ _)
    have aux_sym_3308 : ∀ n (x s : AuxNs223 K 2), (f.pow n).pull q = x * s → ∀ y : auxDef_270 L 2,
        aeval (f.aux_sym_387^[n] y) q = aeval y x * aeval y s := fun n x s e y => by
      rw [← f.aux_eq_lem_9012, ← AuxNs.aux_sym_328.aeval_eq_lem_87, e, map_mul]
    have u : (bind₁ (aux_sym_328.aux_sym_378 g⁻¹).F (map (algebraMap K L) q)).IsHomogeneous (1 * q.totalDegree) :=
      (aux_sym_1492.2.map (algebraMap K L)).aeval _ (aux_sym_328.aux_sym_378 g⁻¹).hom
    have v := prime_lem_31 g⁻¹ (aux_sym_10583.AuxNs2392.alg_hom_of_mvpoly_lem_2 (L := L) aux_sym_1323.irreducible).prime
    obtain ⟨w, hw⟩ := it l
    obtain ⟨r, aux_sym_6612, hr⟩ := aux_sym_5201 L _ k₀ _ c v (.inr ⟨_, _, aux_sym_6944 ((F.map k₀.subtype).aux_decl_214 l)
      (d2.trans (Nat.le_self_pow aux_sym_7933.ne' _)), fun i α => by rw [← eq_of_ring_hom_lem_292, coeff_map]; exact Subtype.prop _,
      C (w ^ (1 * q.totalDegree)) * bind₁ (aux_sym_328.aux_sym_378 g⁻¹).F (map (algebraMap K L) s), MvPolynomial.funext fun y => by
        obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 g.isUnit y
        rw [aux_sym_328.eval_eq_lem_50, aux_sym_328.aux_eq_lem_807, hw, eval_lem u, ev, aux_sym_3308 _ _ _ aux_sym_4257,
          map_mul, map_mul, ev, ev, eval_C, mul_left_comm]⟩)
    obtain ⟨G, hG⟩ : ∃ G, map k₀.subtype G = r • bind₁ (aux_sym_328.aux_sym_378 g⁻¹).F (map (algebraMap K L) q) :=
      mem_range_map_iff_coeffs_subset.2 fun x b => (mem_coeffs_iff.1 b).elim fun α e => ⟨⟨_, hr α⟩, e.2.symm⟩
    refine ⟨_, (pre (fun y => aeval y q = 0) ⟨G, (AuxNs781.mvpoly_eq_lem_164 (IsHomogeneous.of_map k₀.subtype.injective
      (hG ▸ (homogeneousSubmodule _ L _).smul_mem r u)) fun z => smul_ne_zero aux_sym_6612 v.ne_zero (by rw [← hG, z, map_zero])).1,
      fun y => by rw [hG, smul_eval, ev, mul_eq_zero, or_iff_right aux_sym_6612]⟩ (m + l)).aux_lem_284 p1,
      fun y => Or.imp ?_ (p2 y), fun y z => ?_⟩
    · rintro ⟨_ | i, b, z⟩
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 aux_sym_7933
        exact ⟨l, by omega, (aux_sym_3308 _ _ _ aux_sym_4257 y).trans (mul_eq_zero_of_left z _)⟩
      · exact ⟨i, by omega, z⟩
    · exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans z)).imp
        (fun z => ⟨m, by omega, (aux_sym_3308 _ _ _ aux_sym_9620 y).trans (mul_eq_zero_of_left z _)⟩) (aux_sym_838 y)

end aux_sym_10004.T
