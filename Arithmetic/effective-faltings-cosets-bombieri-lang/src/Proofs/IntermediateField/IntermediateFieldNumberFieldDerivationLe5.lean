module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem15
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly86

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6077
open NumberField Height Module MvPolynomial aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace IntermediateFieldNumberFieldNs3

private theorem aux_le_lem_22 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem aux_lem_192 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b :=
  (monotone_nat_of_le_succ (f := fun k => G^[k] b) fun k => by
    show G^[k] b ≤ G^[k + 1] b
    rw [Function.iterate_succ_apply']
    exact aux_le_lem_22 hG _) hij

private theorem aux_le_lem_1970 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P 0).1 h hP

private theorem mvpoly_lem_226 {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 1 1 0 0).2.2.1 i

private theorem mvpoly_lem_66 {σ : Type} {g : ℕ} (a : ℤ) (ha : a.natAbs ≤ 2 ^ g) : aux_sym_388 g (C a : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.2.2.1 a ha

private theorem aux_lem_8754 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem aux_sym_10023 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : aux_sym_388 g P) :
    aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem sum_of_mvpoly_lem_2 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (g + s.card) (∑ i ∈ s, f i) :=
  ((aux_lem_31905 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, aux_sym_6714 h hb, he⟩

private theorem aux_sym_3880 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AuxNs6360 g w x) : AuxNs6360 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, aux_sym_6714 h ha, aux_sym_6714 h hb, h0, he⟩

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : aux_sym_9536 g y 0 :=
  ⟨X none, X_ne_zero _, aux_sym_6714 hg (mvpoly_lem_226 none), by simp⟩

private theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : aux_sym_9536 g y 1 := by
  have hL := aux_lem_31905 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : aux_sym_388 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (aux_lem_31905 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

private theorem aeval_eq_of_mvpoly_alg_hom_lem_7 {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (y : Option (Fin (r + 1)) → L) (hy : y none = algebraMap k L θ) :
    aeval y q = aeval (y ∘ some) (AuxNs4389.aux_sym_9076 θ q) := by
  unfold AuxNs4389.aux_sym_9076
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    cases n with
    | none => simp [hy]
    | some l => simp

variable {C : Type} [Field C] [CharZero C]

private def aux_sym_42 {ι : Type} (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private theorem aux_sym_10227 {ι : Type} (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem coeff_of_intermediate_field_lem (S : AuxNs1802) [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] {N p : ℕ}
    {g : ℕ} (θ : S.k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (lam : Fin p × Fin S.ω.g → S.E)
    (y : Fin N × Fin (S.r + 1) → C) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (h_step_39204 : S.ω.g ≤ g)
    (hc : ∀ a b l, AuxNs302 g θ (S.ω.c a b l)) (j : Fin N) (hn : 0 < n j ∧ n j ≤ g) (i : Fin p)
    (l : Fin (S.r + 1)) : AuxNs6360 (2 * g + 1) (aux_sym_42 (aux_sym_104 θ lam y)) (coeff S θ lam y hθ n o j i l) := by
  choose q hq hqc using fun a => hc a (o j) l
  let f : Option (Fin (S.r + 1)) → Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) :=
    fun o' => o'.elim none fun l' => some (Sum.inr (j, l'))
  have aux_sym_1930 : (n j : C) ≠ 0 := Nat.cast_ne_zero.2 hn.1.ne'
  refine ⟨∑ a, X (some (Sum.inl (i, a))) * rename f (q a), MvPolynomial.C (n j : ℤ), ?_, ?_, ?_, ?_⟩
  · refine aux_sym_6714 ?_ (sum_of_mvpoly_lem_2 Finset.univ _ fun a _ => aux_lem_8754 (mvpoly_lem_226 _) (aux_sym_10023 f (hq a)))
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  · exact mvpoly_lem_66 _ (by rw [Int.natAbs_natCast]; exact (hn.2.trans (by omega : g ≤ 2 * g + 1)).trans Nat.lt_two_pow_self.le)
  · intro h
    have h' := congrArg Subtype.val h
    rw [aux_sym_10227] at h'
    simp at h'
    omega
  · apply Subtype.ext
    have h_step_12338 : ∀ a, aeval (fun o' => (aux_sym_42 (aux_sym_104 θ lam y) (f o') : C)) (q a) =
        aeval (fun m => y (j, m)) (S.ω.c a (o j) l) := by
      intro a
      rw [aeval_eq_of_mvpoly_alg_hom_lem_7 θ (q a) _ rfl, hqc a]
      rfl
    rw [MulMemClass.coe_mul, aux_sym_10227, aux_sym_10227]
    show _ * algHomAevalSumDef S lam y n o j i l = _
    simp only [algHomAevalSumDef, aeval_C, map_sum, map_mul, aeval_X, aeval_rename, Function.comp_def, h_step_12338]
    rw [eq_intCast, Int.cast_natCast, mul_inv_cancel_left₀ aux_sym_1930]
    rfl

end IntermediateFieldNumberFieldNs3

open IntermediateFieldNumberFieldNs3 in
theorem of_intermediate_field_derivation_lem_3 {G : ℕ → ℕ} (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) (S : AuxNs1802) (g : ℕ) (θ : S.k)
    (hS : S.AuxNs3915 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (aux_sym_6910 : ∀ i, aux_sym_6190 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.auxDef_5983 (o j) (fun l => y (j, l))) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => aux_sym_104 θ lam y t)
    (aux_sym_2965 : ∀ i, aux_sym_9536 m (fun t : T₀ => aux_sym_104 θ lam y t) (aux_sym_104 θ lam y i))
    (aux_sym_1508 : Basis (Fin T₀.card) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    (h_step_35907 : aux_sym_8946.auxDef_5423 (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508) (auxDef_812 T₀)) (j₀ : Fin N) (J₀ : Fin T₀.card → Fin p)
    (h0 : aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 J₀ ≠ 0) :
    (∀ J, AuxNs6360 (G^[20] m) (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).x
      (aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 J / aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 J₀)) ∧
    ∀ J, aux_sym_9536 (G^[20] m) ((aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).x ∘ auxDef_812 T₀) (aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 J) := by
  have h_step_55255 := of_derivation_finset_lem_3 hL hG (aux_sym_104 θ lam y) T₀ aux_sym_1508 m hcard hind aux_sym_2965
  obtain ⟨h_step_32240, h_step_50180, -, -, h_step_20468, -, -, h_step_10585, -⟩ := hL
  obtain ⟨_, hD, -⟩ := hS
  let E : AuxNs1828 :=
    { K := gen (aux_sym_104 θ lam y)
      τ := Fin T₀.card
      y := (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).x ∘ auxDef_812 T₀
      indep := h_step_55255.2.1 }
  have aux_sym_3668 : 2 ≤ m := by omega
  have h_step_40784 : m ≤ G m := aux_le_lem_22 hG m
  have hTm : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have aux_sym_7803 : G m ≤ G (G m) := aux_le_lem_22 hG _
  have aux_sym_7114 : G (G m) ≤ G (G (G m)) := aux_le_lem_22 hG _
  have h_step_15217 := aux_le_lem_1970 hG m
  have hτ : ∀ b, T₀.card ≤ b → Fintype.card E.τ ≤ b := fun b h => (Fintype.card_fin _).trans_le h
  have hx : ∀ b, aux_sym_9536 (G m) E.y ((aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).x b) := h_step_55255.2.2.1
  have aux_sym_1515 : ∀ i, aux_sym_9536 (G m) E.y (aux_sym_42 (aux_sym_104 θ lam y) i) := by
    intro i
    by_cases hi : aux_sym_104 θ lam y i = 0
    · have h_step_51736 : aux_sym_42 (aux_sym_104 θ lam y) i = 0 := Subtype.ext hi
      rw [h_step_51736]
      exact aux_lem_19447 _ (by omega)
    · have h1 : aux_sym_42 (aux_sym_104 θ lam y) i = (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).x (Fintype.equivFin _ i).succ :=
        Subtype.ext (by simp [aux_sym_42, aux_decl_605, aux_sym_313, cardDef_55, auxDef_271, hi])
      rw [h1]
      exact hx _
  have hcoeff : ∀ i l, aux_sym_9536 (G (G m)) E.y (coeff S θ lam y hθ n o j₀ i l) := fun i l =>
    (h_step_50180 E (G m) _).1 (aux_sym_42 (aux_sym_104 θ lam y)) _ aux_sym_1515
      (aux_sym_3880 (by omega)
        (coeff_of_intermediate_field_lem S θ hθ lam y n o hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.2 j₀ ⟨(hy j₀).1, (hy j₀).2.1⟩ i l))
  have hderiv : ∀ t l, aux_sym_9536 (G (G m)) E.y (aux_sym_1508 t (aux_sym_296 S θ lam y j₀ l)) := by
    intro t l
    refine h_step_10585 E (G m) (aux_sym_1508 t) (aux_sym_296 S θ lam y j₀ l)
      ⟨hτ _ (hTm.trans h_step_40784), hτ _ (hTm.trans h_step_40784), fun s => ?_⟩ (aux_sym_1515 (some (Sum.inr (j₀, l))))
    show aux_sym_9536 (G m) E.y (aux_sym_1508 t ((aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).x (auxDef_812 T₀ s)))
    rw [show aux_sym_1508 t ((aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).x (auxDef_812 T₀ s)) = if s = t then 1 else 0 from h_step_35907 s t]
    split_ifs
    · exact aux_lem_12297 _ (by omega)
    · exact aux_lem_19447 _ (by omega)
  have hentry : ∀ (J : Fin T₀.card → Fin p) i t, aux_sym_9536 (G (G (G m))) E.y
      (∑ l, coeff S θ lam y hθ n o j₀ (J i) l * aux_sym_1508 t (aux_sym_296 S θ lam y j₀ l)) := by
    intro J i t
    refine (h_step_50180 E (G (G m)) _).1 (Sum.elim (fun aux_sym_3428 : Fin p × Fin (S.r + 1) => coeff S θ lam y hθ n o j₀ aux_sym_3428.1 aux_sym_3428.2)
      (fun aux_sym_4070 : Fin T₀.card × Fin (S.r + 1) => aux_sym_1508 aux_sym_4070.1 (aux_sym_296 S θ lam y j₀ aux_sym_4070.2))) _
      (fun aux_sym_3428 => ?_) ⟨∑ l, X (Sum.inl (J i, l)) * X (Sum.inr (t, l)), MvPolynomial.C 1, ?_, ?_, ?_, ?_⟩
    · rcases aux_sym_3428 with aux_sym_3428 | aux_sym_4070
      · exact hcoeff _ _
      · exact hderiv _ _
    · refine aux_sym_6714 ?_ (sum_of_mvpoly_lem_2 Finset.univ _ fun l _ => aux_lem_8754 (mvpoly_lem_226 _) (mvpoly_lem_226 _))
      rw [Finset.card_univ, Fintype.card_fin]
      have := hD.2.2.2.1
      omega
    · exact mvpoly_lem_66 1 (by simpa using Nat.one_le_two_pow)
    · simp
    · simp [map_sum]
  have h_step_19501 : ∀ J, aux_sym_9536 (G (G (G (G m)))) E.y (aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 J) := fun J =>
    (h_step_50180 E (G (G (G m))) (Fin T₀.card)).2
      (Matrix.of fun i t => ∑ l, coeff S θ lam y hθ n o j₀ (J i) l * aux_sym_1508 t (aux_sym_296 S θ lam y j₀ l))
      (by rw [Fintype.card_fin]; omega) fun i t => hentry J i t
  have h_step_17156 : G m ≤ G^[6] m := aux_lem_192 hG m (i := 1) (by norm_num)
  refine ⟨fun J => ?_, fun J => aux_sym_10705 (aux_lem_192 hG m (i := 4) (by norm_num)) (h_step_19501 J)⟩
  have hinv := (h_step_32240 E _ _ _ (h_step_19501 J₀) (h_step_19501 J)).2.2.2.1
  have h_step_28292 := (h_step_32240 E (G (G (G (G (G m))))) _ _ (aux_sym_10705 (aux_le_lem_22 hG _) (h_step_19501 J)) hinv).2.1
  rw [div_eq_mul_inv]
  refine aux_sym_3880 (aux_lem_192 hG m (i := 7) (by norm_num))
    (h_step_20468 E _ _ (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).x _ ⟨hτ _ (hTm.trans (h_step_40784.trans h_step_17156)),
      (Fintype.card_fin _).trans_le (h_step_55255.1.trans h_step_17156), fun b => aux_sym_10705 h_step_17156 (hx b)⟩ h_step_28292 ?_)
  exact (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).intermediate_field_fld_3.ge IntermediateField.mem_top

end AuxNs3019.AuxNs3294.AuxNs6077
