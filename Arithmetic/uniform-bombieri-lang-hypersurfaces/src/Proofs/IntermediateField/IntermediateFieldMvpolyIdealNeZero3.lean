import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal33
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff17
set_option autoImplicit false
open MvPolynomial IntermediateField aux_sym_10583 AuxNs AuxNs6474
open Fintype (card)
open scoped Classical
noncomputable section

namespace AuxNs5378.K.AuxNs1703
variable {K σ κ : Type} [Field K] [Algebra aux_sym_7787 K] {g : ℕ}
theorem aux_sym_713 (p q : κ → MvPolynomial σ aux_sym_7787) (P : MvPolynomial κ aux_sym_7787) : ∃ D Q : MvPolynomial σ aux_sym_7787, ∀ (L : Type) [Field L] [Algebra aux_sym_7787 L]
    (z : σ → L) (w : κ → L), (∀ l, aeval z (q l) ≠ 0 ∧ aeval z (q l) * w l = aeval z (p l)) → aeval z D ≠ 0 ∧ aeval z D * aeval w P = aeval z Q := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨1, MvPolynomial.C c, fun L _ _ z w _ => by simp⟩
  | add P P' a b =>
    obtain ⟨⟨D, Q, a⟩, D', Q', b⟩ := And.intro a b
    refine ⟨D * D', D' * Q + D * Q', fun L _ _ z w h => ?_⟩
    simp only [map_mul, map_add]
    exact ⟨mul_ne_zero (a L z w h).1 (b L z w h).1, by rw [← (a L z w h).2, ← (b L z w h).2]; ring⟩
  | mul_X P l a =>
    obtain ⟨D, Q, a⟩ := a
    refine ⟨D * q l, Q * p l, fun L _ _ z w h => ?_⟩
    simp only [map_mul, aeval_X]
    exact ⟨mul_ne_zero (a L z w h).1 (h l).1, by rw [← (a L z w h).2, ← (h l).2]; ring⟩
variable [Fintype σ]
theorem aux_sym_105 (aux_sym_5331 : auxDef_4762) (c : card σ + 2 ≤ g) {P Q : MvPolynomial σ aux_sym_7787} (p : AuxNs30 g P) (q : AuxNs30 g Q) :
    AuxNs30 (U 1 g) (P + Q) ∧ AuxNs30 (U 1 g) (P * Q) := by
  have := (aux_sym_5331 aux_sym_7787 σ (Fin 2) g (by rwa [Fintype.card_fin])).2.1 ![P, Q] (Fin.forall_fin_two.2 ⟨p, q⟩)
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at this
  exact this
theorem aux_sym_218 (cmp : auxDef_10406) (c : card σ ≤ g) (aux_sym_10007 : ∀ p : Ideal (MvPolynomial σ aux_sym_7787), p.IsPrime → ∃ z : σ → K, aux_sym_407 aux_sym_7787 z = p)
    {S : Set (σ → K)} (d : aux_sym_7622 g S) {z : σ → K} (m : z ∈ S) (h : ∀ z' ∈ S, aux_sym_407 aux_sym_7787 z' ≤ aux_sym_407 aux_sym_7787 z → aux_sym_407 aux_sym_7787 z ≤ aux_sym_407 aux_sym_7787 z') :
    AuxNs620 (U 20 g) (aux_sym_407 aux_sym_7787 z) := by
  obtain ⟨p, a, b, l, e⟩ := cmp K σ Empty g (by simpa using c) S z d m
  obtain ⟨z', rfl⟩ := aux_sym_10007 p a
  rw [← le_antisymm l (h z' (e z' (aux_sym_11009.self z')) l)]
  exact b
theorem all (aux_sym_5331 : auxDef_4762) (c : card σ ≤ g) (N : Submonoid (MvPolynomial σ aux_sym_7787)) : ∃ P ∈ N, AuxNs30 (U 2 g) P ∧ ∀ Q ∈ N, Q ≠ 0 → AuxNs30 g Q → Q ∣ P := by
  obtain ⟨F, a, b, d, e⟩ := aux_sym_4293 (g := g) (aux_sym_5331 aux_sym_7787 σ Empty g (by simpa using c)).2.2.2.1
    (fun i l => mvpoly_lem_295 (Nat.zero_lt_of_lt l) (Int.cast_natCast (R := aux_sym_7787) i ▸ aux_lem_14828 (q := i) l)) N
  exact ⟨_, d, ((aux_sym_5331 aux_sym_7787 σ F (U 1 g) (by rw [Fintype.card_coe]; omega)).2.1 Subtype.val fun l =>
    AuxNs30.mono (b l.1 l.2) (aux_le_lem_2112 1 g)).2.mono (aux_sym_604 (b := 1) le_rfl), e⟩
variable [Fintype κ]
theorem proj (aux_sym_3597 : aux_sym_1728) [i : IsAlgClosed K] (c : card κ + card σ ≤ g) (R : (κ → K) → (σ → K) → Prop)
    (h : ∀ w z w' z', aux_sym_10453 g (Sum.elim w z) (Sum.elim w' z') → R w z → R w' z') : aux_sym_7622 (U 9 g) {w | ∃ z, R w z} :=
  fun w w' s ⟨z, r⟩ => ((aux_sym_3597 K κ σ g c i).1 K w w' z s).imp fun z' e => h w z w' z' e r
theorem aux_sym_4418 (cmp : auxDef_10406) (aux_sym_3597 : aux_sym_1728) (aux_sym_7269 : auxDef_10264) (aux_sym_5331 : auxDef_4762) (c : card σ + card κ ≤ g) (a : σ → K) (b : κ → K) (h : AuxNs1704 g a)
    (q : ∀ l, AuxNs7 g a (b l)) : AuxNs1704 (U 35 g) b := by
  obtain ⟨L, _, _, _, _, _, -, aux_sym_10007⟩ := aux_sym_7269 aux_sym_7787 K
  choose p q p1 aux_sym_1323 n e using q
  let j := IsScalarTower.toAlgHom aux_sym_7787 K L
  have ev : ∀ {τ : Type} (z : τ → K) (P : MvPolynomial τ aux_sym_7787), aeval (j ∘ z) P = j (aeval z P) := fun z P => (comp_aeval_apply z j P).symm
  have aux_sym_9412 : ∀ {τ : Type} (z : τ → K), aux_sym_407 aux_sym_7787 (j ∘ z) = aux_sym_407 aux_sym_7787 z := fun z => Ideal.ext fun P =>
    show aeval (j ∘ z) P = 0 ↔ aeval z P = 0 by rw [ev, map_eq_zero]
  have g1 : g + 65536 ≤ U 1 g := aux_le_lem_7045 0 g
  have aux_sym_8244 := aux_le_lem_2112 3 g
  have aux_sym_3724 := proj (K := L) (κ := κ) (σ := σ) (g := U 3 g) aux_sym_3597 (by omega) (fun w z => aux_sym_407 aux_sym_7787 a ≤ aux_sym_407 aux_sym_7787 z ∧
      ∀ l, aeval z (q l) ≠ 0 ∧ aeval z (q l) * w l = aeval z (p l)) fun w z w' z' s r => by
    have t : ∀ P : MvPolynomial σ aux_sym_7787, AuxNs30 g P → AuxNs30 (U 1 g) (rename Sum.inr P : MvPolynomial (κ ⊕ σ) aux_sym_7787) := fun P u =>
      (u.mono (aux_le_lem_2112 1 g)).aux_sym_9758 (by omega) Sum.inr_injective
    have u : ∀ P : MvPolynomial σ aux_sym_7787, AuxNs30 g P → (aeval z P = 0 ↔ aeval z' P = 0) := fun P v => by
      simpa only [aeval_rename, Sum.elim_comp_inr] using s _ ((t P v).mono (aux_sym_2393 (by omega) le_rfl))
    refine ⟨h.2.le fun P m v => (u P v).1 (r.1 m), fun l => ⟨mt (u _ (aux_sym_1323 l)).2 (r.2 l).1, ?_⟩⟩
    have cc : card (κ ⊕ σ) + 2 ≤ U 1 g := by rw [Fintype.card_sum]; omega
    have := s _ ((aux_sym_105 aux_sym_5331 (cc.trans (aux_le_lem_2112 1 _)) (aux_sym_105 aux_sym_5331 cc (t _ (aux_sym_1323 l)) (aux_sym_10128 (by omega) (.inl l))).2
      (aux_sym_105 aux_sym_5331 cc (mvpoly_lem_295 (by omega) (aux_lem_14828 (q := -1) (by omega))) (t _ (p1 l))).2).1.mono (aux_sym_604 (b := 2) (aux_sym_604 (b := 1) le_rfl)))
    simp only [map_add, map_mul, aeval_rename, Sum.elim_comp_inr, aeval_X, Sum.elim_inl, Int.cast_neg, Int.cast_one, map_neg, map_one,
      neg_one_mul, add_neg_eq_zero] at this
    exact this.1 (r.2 l).2
  have hR : ∀ l, aeval (j ∘ a) (q l) ≠ 0 ∧ aeval (j ∘ a) (q l) * (j ∘ b) l = aeval (j ∘ a) (p l) := fun l => by
    rw [ev, ev]
    exact ⟨(map_ne_zero j).2 (n l), (map_mul j _ _).symm.trans (congrArg j (e l))⟩
  refine ⟨(le_add_self.trans c).trans (aux_le_lem_2112 _ _), ?_⟩
  rw [← aux_sym_9412 b]
  refine (aux_sym_218 cmp (((le_add_self.trans c).trans aux_sym_8244).trans (aux_le_lem_2112 9 _)) (aux_sym_10007 κ).1 aux_sym_3724 (z := j ∘ b) ⟨j ∘ a, (aux_sym_9412 a).ge, hR⟩
    fun w r _ P m => ?_).mono (aux_sym_604 (b := 12) (aux_sym_604 (b := 3) le_rfl))
  obtain ⟨z, r1, r2⟩ := r
  obtain ⟨D, Q, y⟩ := aux_sym_713 p q P
  have m' : aeval b P = 0 := (aux_sym_9412 b).le m
  have v : Q ∈ aux_sym_407 aux_sym_7787 a := (y K a b fun l => ⟨n l, e l⟩).2.symm.trans (by rw [m', mul_zero])
  exact (mul_eq_zero.1 ((y L z w r2).2.trans (r1 v))).resolve_left (y L z w r2).1
theorem aux_sym_3763 (h_step_15251 : submoduleIdealAlgHomDef_2) (aux_sym_3597 : aux_sym_1728) (aux_sym_7269 : auxDef_10264) (aux_sym_5331 : auxDef_4762) (c : card σ + card κ ≤ g) (a : σ → K) (f : κ → σ) (h : AuxNs547 g (aux_sym_407 aux_sym_7787 a)) :
    AuxNs547 (U 20 g) (aux_sym_407 aux_sym_7787 (a ∘ f)) := by
  obtain ⟨L, _, _, cl, _, _, un, -⟩ := aux_sym_7269 aux_sym_7787 K
  obtain ⟨e, he⟩ := aux_decl_225 (K := L) (T := {P ∈ aux_sym_407 aux_sym_7787 a | P.totalDegree ≤ g}) fun _ u => u.2
  have h' : aux_sym_407 aux_sym_7787 a = Ideal.span {P ∈ aux_sym_407 aux_sym_7787 a | P.totalDegree ≤ g} := h
  rw [← h'] at he
  have cs : card σ ≤ g := le_self_add.trans c
  obtain ⟨N, n, b⟩ : ∃ N, card (σ → Fin (g + 1)) ≤ N ∧ N * N + N + ((g + 1) * (g + 1) + (g + 1)) ≤ U 1 g := by
    have a0 : ∀ j, AuxNs3482.Le j (AuxNs3482.T 0 (U 0 g)) g := fun _ => AuxNs3482.Le.aux_decl_256 ((aux_le_lem_2112 0 g).trans (AuxNs3482.aux_le_lem_4708 0 _))
    have a1 : AuxNs3482.Le 1 (AuxNs3482.T 0 (U 0 g)) (g + 1) := (a0 0).add (AuxNs3482.Le.aux_lem_283 (by omega))
    have a3 : AuxNs3482.Le 3 (AuxNs3482.T 0 (U 0 g)) ((g + 1) ^ g) := a1.pow (a0 1)
    exact ⟨(g + 1) ^ g, by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_le_pow_right g.succ_pos cs,
      aux_le_lem_9081 0 6 (((a3.mul a3).add (a3.mono (by omega))).add (((a1.mul a1).add (a1.mono (by omega))).mono (by omega)))⟩
  have nn := Nat.mul_le_mul n n
  have sq : card σ * g + 1 ≤ (g + 1) * (g + 1) := by nlinarith [Nat.mul_le_mul_right g cs]
  have g2 : U 1 g ≤ U 2 g := aux_sym_2393 (by omega) le_rfl
  have aux_sym_712 := aux_le_lem_2112 9 (U 2 g)
  have cc : card (((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) + card (σ → Fin (g + 1)) + 2 ≤ U 1 g := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]; omega
  have aux_sym_3724 := proj (K := L) (κ := (σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) (σ := σ) (g := U 2 g) aux_sym_3597 (by rw [Fintype.card_sum] at cc; omega)
    (fun v z => (∀ i, ∑ m, v (.inl (i, m)) * ∏ s, z s ^ (m s : ℕ) = 0) ∧ ∀ l, v (.inr l) = z (f l)) fun v z v' z' s r => by
    refine ⟨fun i => ?_, fun l => (aux_sym_3635 (k := aux_sym_7787) (Sum.elim v' z') (.inl (.inr l)) (.inr (f l))).1 ((s _ ((aux_sym_105 aux_sym_5331 (g := U 1 g) (by omega) (aux_sym_10128 (by omega) _)
      (aux_lem_8133 (by omega) (aux_lem_14828 (q := -1) (by omega)) (by rw [Finsupp.degree_single]; omega))).1.mono (aux_sym_604 (b := 1) le_rfl))).1
        ((aux_sym_3635 (k := aux_sym_7787) (Sum.elim v z) (.inl (.inr l)) (.inr (f l))).2 (r.2 l)))⟩
    have t : ∀ m : σ → Fin (g + 1), AuxNs30 (U 1 g) (X (.inl (.inl (i, m))) * ∏ s, X (.inr s) ^ (m s : ℕ) :
        MvPolynomial (((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) aux_sym_7787) := fun m => by
      obtain ⟨u, y, d⟩ := term (k := aux_sym_7787) (Sum.inl (Sum.inl (i, m)) : ((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) Sum.inr m
      rw [y]
      exact aux_lem_8133 (by omega) (aux_lem_22122 (by omega)) (by omega)
    have := s _ (((aux_sym_5331 aux_sym_7787 _ (σ → Fin (g + 1)) (U 1 g) (le_self_add.trans cc)).2.1 _ t).1.mono (aux_sym_604 (b := 1) le_rfl))
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr] at this
    exact this.1 (r.1 i)
  have w := (((h_step_15251 L κ ((σ → Fin (g + 1)) × (σ → Fin (g + 1))) (U 9 (U 2 g)) (by rw [Fintype.card_prod]; omega) cl).1 _
    (fun im => algebraMap aux_sym_7787 L (e im.1 im.2)) un aux_sym_3724).2 _ (Set.mem_insert _ _)).1
  have : (aux_sym_407 aux_sym_7787 a).IsPrime := RingHom.ker_isPrime _
  obtain ⟨T, t1, t2⟩ := aux_decl_44 (aux_sym_407 aux_sym_7787 a) f (by exact fun x => exists_congr fun z => and_congr_left' (he z)) w fun _ u => u.2
  exact (AuxNs547.aux_decl_157 ((Ideal.ext fun P => show aeval (a ∘ f) P = 0 ↔ aeval a (rename f P) = 0 by rw [aeval_rename]).trans t1) t2).mono
    (aux_sym_604 (b := 11) (aux_sym_604 (b := 2) le_rfl))
end AuxNs1703
open AuxNs1703
theorem aux_lem_20199 (cmp : auxDef_10406) (h_step_15251 : submoduleIdealAlgHomDef_2) (aux_sym_3597 : aux_sym_1728) (aux_sym_7269 : auxDef_10264) (aux_sym_5331 : auxDef_4762) : mvpolyIdealOptionDef := fun K σ κ _ _ _ _ g c => by
  have cs : card σ ≤ g := le_self_add.trans c
  refine ⟨aux_sym_4418 cmp aux_sym_3597 aux_sym_7269 aux_sym_5331 c, fun I h p m => ?_, fun p hp => ⟨?_, ?_⟩, aux_sym_3763 h_step_15251 aux_sym_3597 aux_sym_7269 aux_sym_5331 c, fun a t h u =>
    ⟨by rw [Fintype.card_option]; omega, AuxNs620.aux_decl_157 (s := rename some '' {P ∈ aux_sym_407 aux_sym_7787 a | AuxNs30 g P})
      ((opt u).trans ((congrArg (Ideal.map (rename some)) h.2).trans (Ideal.map_span _ _)))
      (Set.forall_mem_image.2 fun P v => (v.2.mono g.le_succ).aux_sym_9758 g.succ_pos (Option.some_injective σ))⟩⟩
  · obtain ⟨L, _, _, _, _, _, -, aux_sym_10007⟩ := aux_sym_7269 aux_sym_7787 K
    obtain ⟨z, rfl⟩ := (aux_sym_10007 σ).1 p m.1.1
    exact (aux_sym_218 cmp cs (aux_sym_10007 σ).1 h.aux_sym_3724 m.1.2 fun z' u l => m.2 ⟨RingHom.ker_isPrime _, u⟩ l).mono (aux_sym_2393 (by omega) le_rfl)
  · obtain ⟨P, a, b, d⟩ := all aux_sym_5331 cs p.primeCompl
    exact ⟨P, a, b, fun Q n => d Q n fun e => n (e ▸ p.zero_mem)⟩
  · obtain ⟨P, a, b, d⟩ := all aux_sym_5331 cs
      { carrier := {P | P ∉ p ∧ ∃ e, P.IsHomogeneous e}
        mul_mem' := fun ⟨a, _, b⟩ ⟨c, _, d⟩ => ⟨hp.mul_notMem a c, _, b.mul d⟩
        one_mem' := ⟨(Ideal.ne_top_iff_one p).1 hp.ne_top, 0, isHomogeneous_one _ _⟩ }
    exact ⟨P, a.1, b, a.2, fun Q n u v => d Q ⟨n, v⟩ (fun e => n (e ▸ p.zero_mem)) u⟩
end AuxNs5378.K
