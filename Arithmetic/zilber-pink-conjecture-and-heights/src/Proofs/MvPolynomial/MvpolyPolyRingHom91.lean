import Proofs.MvPolynomial.MvpolySubmoduleLinearMapIff7
import Proofs.NumberField.NumberFieldMvpolyPoly139
import Proofs.General.AuxLemmas1470
import Proofs.IntermediateField.IntermediateFieldMatrixIdealMem
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEq17

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 MvPolynomial Set aux_sym_4729.K
open scoped Classical
def AuxNs5295 (F : ℕ → ℕ) : Prop := auxDef_2177 fun T m R => ∀ (E : Set T.G) x, m.AuxNs243 aux_sym_4014 x → 1 ∈ E → (∀ g ∈ E, g⁻¹ ∈ E ∧ aux_sym_4881 m R m g) →
  m.Γ ≤ .closure (E ∩ m.Γ) → ∀ j ≤ R, ∀ f ∈ T.aux_sym_35 m.Γ, T.aux_sym_235 j f →
    (∀ w : List T.G, w.length ≤ F R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → ∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0
theorem AuxNs5295.mono : J.AuxNs407 AuxNs5295 := fun _ _ l h T m R a E x b c d e j u f v t z =>
  h T m R a E x b c d e j u f v t fun w s => z w (s.trans (l R))
namespace aux_sym_8725
theorem aux_lem_356 {G α : Type} [Group G] {E : Set G} (aux_sym_4960 : ∀ g ∈ E, g⁻¹ ∈ E) (φ : G → α) (h : ∀ a b s, φ a = φ b → φ (a * s) = φ (b * s))
    (Z : Finset α) (z : ∀ g ∈ Subgroup.closure E, φ g ∈ Z) {g} (u : g ∈ Subgroup.closure E) :
    ∃ t : List G, t.length ≤ Z.card ∧ (∀ s ∈ t, s ∈ E) ∧ φ g = φ t.prod := by
  obtain ⟨i, l, e⟩ := aux_sym_472 (f := fun i => {a ∈ (Z : Set α) | ¬ ∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ a = φ t.prod}) (c := Z.card)
    (fun i a u => ⟨u.1, fun ⟨t, p, q⟩ => u.2 ⟨t, p.trans i.le_succ, q⟩⟩) (Z.finite_toSet.subset (sep_subset _ _))
    ((ncard_le_ncard (sep_subset _ _) Z.finite_toSet).trans (ncard_coe_finset Z).le)
  have k : ∀ a ∈ Subgroup.closure E, ∀ s ∈ E, (∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ φ a = φ t.prod) →
      ∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ φ (a * s) = φ t.prod := fun a m s n ⟨t, p, q, r⟩ => by_contra fun o =>
    (e ⟨z _ (mul_mem m (Subgroup.subset_closure n)), o⟩).2 ⟨t ++ [s], by simpa using p, List.forall_mem_append.2 ⟨q, by simpa using n⟩,
      by simpa using h _ _ s r⟩
  refine Exists.imp (fun t => And.imp_left (le_trans · l)) ?_
  induction u using Subgroup.closure_induction_right with
  | one => exact ⟨[], i.zero_le, by simp, rfl⟩
  | mul_right a m s n p => exact k a m s n p
  | mul_inv_cancel a m s n p => exact k a m _ (aux_sym_4960 s n) p
variable {T : aux_sym_6157} (m : T.aux_sym_6412) {E : Set T.G} {g : T.G} {R : ℕ}
theorem aeval_eq_lem_122 (x : T.X) (P : MvPolynomial m.κ aux_sym_4014) : aeval (aux_sym_6799 m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply _ _ P).symm
theorem aeval_mem_of_mvpoly_lem_34 (P : MvPolynomial m.κ aux_sym_4014) : aeval m.z P ∈ T.aux_sym_35 m.Γ := (m.full _).2 ((Algebra.adjoin_range_eq_range_aeval aux_sym_4014 m.z).ge ⟨P, rfl⟩)
theorem mvpoly_aeval_lem_63 {f} (h : f ∈ T.aux_sym_35 m.Γ) : ∃ P : MvPolynomial m.κ aux_sym_4014, aeval m.z P = f :=
  (Algebra.adjoin_range_eq_range_aeval aux_sym_4014 m.z).le ((m.full f).1 h)
theorem aux_eq_lem_9492 (h : g ∈ m.Γ) (x : T.X) : aux_sym_6799 m (g • x) = aux_sym_6799 m x := funext fun i =>
  (congrArg (T.ev (g • x)) (m.aux_sym_961 i g h)).symm.trans (T.aux_sym_2867 g _ x)
theorem aux_eq_lem_3534 (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [aux_eq_lem_303, inv_inv]
theorem aux_sym_299 (x : T.X) (f : T.R) : IsAlgebraic (Algebra.adjoin aux_sym_4014 (range (aux_sym_6799 m x))) (T.ev x f) :=
  ((m.aux_lem_5776 f).map_of_comp_eq (T := Algebra.adjoin aux_sym_4014 (range (aux_sym_6799 m x))) (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict
    (Algebra.adjoin aux_sym_4014 (range (aux_sym_6799 m x))) fun a => m.aux_sym_4136 (S := (Algebra.adjoin aux_sym_4014 (range (aux_sym_6799 m x))).toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ Algebra.adjoin aux_sym_4014 _ by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c)
      (fun i => Algebra.subset_adjoin (R := aux_sym_4014) ⟨i, rfl⟩) a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic
variable (E) in
def aux_sym_2857 (w y : m.κ → ℂ) : Prop := ∃ g ∈ E, ∃ a : T.X, w = aux_sym_6799 m a ∧ y = aux_sym_6799 m (g • a)
theorem aux_lem_32236 (o : 1 ∈ E) (a : T.X) : aux_sym_2857 m E (aux_sym_6799 m a) (aux_sym_6799 m a) := ⟨1, o, a, rfl, by rw [one_smul]⟩
theorem aux_sym_3150 (o : 1 ∈ E) : AuxNs1361 aux_sym_4014 (aux_sym_2857 m E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨g, -, a, rfl, rfl⟩
    exact aux_lem_32236 m o _
  · rintro _ _ ⟨g, -, a, rfl, rfl⟩
    exact aux_le_lem_7291 fun i => (T.aux_sym_2867 g (m.z i) a).subst (aux_sym_299 m (g • a) _)
  · rintro w _ ⟨g, -, a, rfl, -⟩ s z
    obtain ⟨c, u, n⟩ := ((m.aux_sym_8060 _).1 ⟨a, rfl⟩).1
    obtain ⟨b, rfl⟩ := (m.aux_sym_8060 w).2 ⟨⟨c, u, fun i t e => n i t ((aeval_X _ i).symm.trans (s _ ((aeval_X _ i).trans e)))⟩, fun P e => z P (by
      rintro _ ⟨-, -, b, rfl, -⟩
      rw [aeval_eq_lem_122, e, map_zero])⟩
    exact aux_lem_32236 m o b
  rintro S _ _ h c u ⟨g, e, a, rfl, rfl⟩ z
  obtain ⟨ι, _, γ, ⟨i, q⟩, fx⟩ := m.norm (.X - .C (T.ρ g⁻¹ (aeval m.z h)))
  choose Q hQ using fun n => mvpoly_aeval_lem_63 m (fx n)
  have k : (∏ i, (Polynomial.X - Polynomial.C (T.ρ g⁻¹ (aeval m.z h))).map (T.ρ (γ i) : T.R →+* T.R)).map (T.ev a : T.R →+* ℂ) =
      Polynomial.X ^ Fintype.card ι := Polynomial.ext fun n => by
    have ce : ∀ w : m.κ → ℂ, aeval w (if n = Fintype.card ι then 1 else 0 : MvPolynomial m.κ aux_sym_4014) = (Polynomial.X ^ Fintype.card ι).coeff n :=
      fun w => by rw [Polynomial.coeff_X_pow]; split_ifs; exacts [map_one _, map_zero _]
    have := c.2 (Q n - if n = Fintype.card ι then 1 else 0) fun w t => by
      obtain ⟨-, -, b, rfl, -⟩ := u w t
      have v : ∀ i, T.ev b (T.ρ (γ i) (T.ρ g⁻¹ (aeval m.z h))) = 0 := fun i => by
        rw [aux_eq_lem_303, aux_eq_lem_3534, ← aeval_eq_lem_122]
        exact z _ t _ ⟨g, e, _, (aux_eq_lem_9492 m (inv_mem (γ i).2) b).symm, rfl⟩
      rw [map_sub, ce, aeval_eq_lem_122, hQ, sub_eq_zero]
      refine (Polynomial.coeff_map (T.ev b : T.R →+* ℂ) n).symm.trans (congrArg (Polynomial.coeff · n) ?_)
      rw [Polynomial.map_prod, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i _ => by simpa using v i
    rw [map_sub, ce, aeval_eq_lem_122, hQ, sub_eq_zero] at this
    exact (Polynomial.coeff_map _ n).trans this
  replace k := congrArg (Polynomial.eval (T.ev a (T.ρ g⁻¹ (aeval m.z h)))) k
  rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [q]; simp), Polynomial.eval_pow,
    Polynomial.eval_X, aux_eq_lem_3534, ← aeval_eq_lem_122] at k
  exact by_contra fun n => pow_ne_zero _ n k.symm
theorem aux_sym_302 (b : 0 < R) (c : Fintype.card m.κ ≤ R) (aux_sym_4960 : ∀ g ∈ E, g⁻¹ ∈ E) (l : m.Γ ≤ .closure (E ∩ m.Γ)) (s : aux_sym_4881 m R m g) {a a' : T.X}
    (e : aux_sym_6799 m a = aux_sym_6799 m a') : ∃ t : List T.G, t.length ≤ R ^ R ∧ (∀ s ∈ t, s ∈ E) ∧ aux_sym_6799 m (g • a') = aux_sym_6799 m (g • t.prod • a) := by
  obtain ⟨γ, u, rfl⟩ := m.sep _ m.op.1 le_rfl a a' fun f h => by
    obtain ⟨P, rfl⟩ := mvpoly_aeval_lem_63 m h
    exact (aeval_eq_lem_122 m a' P).symm.trans (e ▸ aeval_eq_lem_122 m a P)
  choose Q aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 using s
  obtain ⟨t, t1, t2, aux_sym_9222⟩ := aux_lem_356 (E := E ∩ m.Γ) (fun g h => ⟨aux_sym_4960 g h.1, inv_mem h.2⟩) (fun γ j => T.ρ γ⁻¹ (T.ρ g⁻¹ (m.z j)))
    (fun a b s h => funext fun j => by rw [mul_inv_rev, mul_inv_rev, aux_eq_lem_12397 s⁻¹, aux_eq_lem_12397 s⁻¹]; exact congrArg _ (congrFun h j))
    (Fintype.piFinset fun j => (Q j).roots.toFinset) (fun γ h => Fintype.mem_piFinset.2 fun j => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (aux_sym_1323 j).ne_zero).2 (by
        have : (Q j).map (T.ρ γ⁻¹ : T.R →+* T.R) = Q j := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (by
          obtain ⟨P, -, p⟩ := aux_sym_4257 j i
          rw [p]
          exact aeval_mem_of_mvpoly_lem_34 m P _ (inv_mem ((Subgroup.closure_le _).2 inter_subset_right h)))
        rw [← this]
        exact (Polynomial.eval_map ..).trans ((Polynomial.eval₂_hom _ _).trans (by rw [aux_sym_9620, map_zero]))))) (l u)
  refine ⟨t, t1.trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ R fun j _ => (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (aux_sym_1492 j))).trans (Nat.pow_le_pow_right b c))), fun s h => (t2 s h).1, funext fun j => ?_⟩
  have := congrArg (T.ev a) (congrFun aux_sym_9222 j)
  rwa [aux_eq_lem_3534, aux_eq_lem_3534, aux_eq_lem_3534, aux_eq_lem_3534] at this
theorem aux_decl_49 (aux_sym_407 : auxDef_9569) (aux_sym_3597 : auxDef_12621) {F : ℕ → ℕ} (G : AuxStruct114 F) (aux_sym_8744 : auxDef_6583 F) : AuxNs5295 (aux_sym_8270 (aux_sym_17 (aux_sym_8270 F))) := by
  intro T m R a E x r o s l j aux_sym_10144 f fx dg z g u
  have : Countable aux_sym_4014 := ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ aux_sym_4014) => mem_algebraicClosure_iff.1 a).to_subtype
  have b := a.1
  have aux_sym_9391 := J.aux_le_lem_12 G R
  have G' := J.aux_lem_20590 (J.aux_lem_10807 G)
  obtain ⟨P, rfl⟩ := mvpoly_aeval_lem_63 m fx
  rw [AuxNs64.aeval_eq_of_mvpoly_lem_48 m j P dg] at z ⊢
  have n1 : aux_sym_2733 (aux_sym_6872 G' b) (F R) 1 := ⟨(J.aux_le_lem_7285 G R).trans (J.aux_le_lem_2417 (J.aux_lem_10807 G) R)⟩
  have aux_sym_6544 : aux_sym_2733 (aux_sym_6872 G' b) ((A 70)^[F R + 1] (F R + 1)) 3 := ⟨(((J.aux_lem_10807 G).mono.le_iterate_of_le (fun R => aux_sym_4136 G (by decide) R) _ _).trans
    (J.aux_lem_28344 (J.aux_lem_10807 G) (J.aux_le_lem_12 (J.aux_lem_10807 G) _) _)).trans ((G'.mono (aux_sym_5 (aux_sym_6872 G' b) _ 2)).trans ((aux_sym_6872 G' b).aux_decl_289 2).ge)⟩
  refine (aeval_eq_lem_122 m _ _).symm.trans ((aux_sym_4091 aux_sym_407 aux_sym_3597 (aux_sym_3150 m o) (B := fun ρ => {w | ∃ t : List T.G, t.length ≤ ρ * (R ^ R + 1) ∧ (∀ s ∈ t, s ∈ E) ∧
    w = aux_sym_6799 m (t.prod • x)}) (O := {aux_sym_6799 m (g • x)}) ?_ ?_ ⟨_, [], Nat.zero_le _, by simp, rfl⟩ (R := F R + 1) (b.trans (by omega))
    (a.2.1.trans_lt (by omega)) (K.P.aux_lem_13039 (R := F R) ?_ (Nat.le_succ _)) le_rfl rfl).2 _
      ((homogeneousComponent_isHomogeneous j P).totalDegree_le.trans (by omega)) ?_)
  · rintro ρ _ ⟨t, t1, t2, rfl⟩
    refine ⟨aux_lem_32236 m o _, ⟨fun i => ⟨_, mem_algebraicClosure_iff.2 ((aux_eq_lem_3534 _ x _).subst (aux_sym_6412.aux_lem_29301 r _))⟩, rfl⟩, ?_⟩
    rintro _ ⟨g, h, a', e, rfl⟩
    obtain ⟨t', p1, p2, aux_sym_838⟩ := aux_sym_302 m (K.P.aux_sym_105 b) a.2.1 (fun g h => (s g h).1) l (s g h).2 e
    refine ⟨g :: (t' ++ t), by rw [List.length_cons, List.length_append, add_one_mul]; omega,
      List.forall_mem_cons.2 ⟨h, List.forall_mem_append.2 ⟨p2, t2⟩⟩, by rw [aux_sym_838, List.prod_cons, List.prod_append, mul_smul, mul_smul]⟩
  · rintro Y st ρ _ ⟨t, -, t2, rfl⟩ y _ rfl
    have : ∀ g ∈ Subgroup.closure E, aux_sym_6799 m (g • t.prod • x) ∈ Y := fun g u => by
      induction u using Subgroup.closure_induction_left with
      | one => rwa [one_smul]
      | mul_left g h g' _ p => exact st _ p _ ⟨g, h, _, rfl, by rw [mul_smul]⟩
      | inv_mul_cancel g h g' _ p => exact st _ p _ ⟨_, (s g h).1, _, rfl, by rw [mul_smul]⟩
    simpa [mul_smul] using this _ (mul_mem u (inv_mem (list_prod_mem fun s h => Subgroup.subset_closure (t2 s h))))
  · rintro _ ⟨_, _⟩ _ p e ⟨g, h, y, rfl, rfl⟩
    obtain ⟨y', rfl⟩ := aux_sym_8744 T m R a m.κ _ a.2.1 (s g h).2 _ _ _ p e ⟨y, Prod.ext rfl (funext fun i => aux_eq_lem_3534 g y _)⟩
    exact ⟨g, h, y', rfl, funext fun i => aux_eq_lem_3534 g y' _⟩
  rintro _ ⟨t, t1, t2, rfl⟩
  exact (aeval_eq_lem_122 m _ _).trans (z t (t1.trans (aux_sym_5 (aux_sym_6872 G' b) _ 99)) t2)

end aux_sym_8725
end aux_sym_4729.M
